import FiniteBound
import Terminal
import Partition

/-! A strictly positive law on a finite product has a finite (possibly large)
single-site entropy constant. This allows us to check that the deletion class
has witnesses before using its lower bound. -/
noncomputable section
namespace Live
open EntropyBridge Finset Function
variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
theorem product_path (x y : V → A) :
    Relation.ReflTransGen (Move (fun i (z : V → A) => z i)) x y := by
  have aux (S : Finset V) : Relation.ReflTransGen (Move (fun i (z : V → A) => z i))
      x (fun j => if j ∈ S then y j else x j) := by
    induction S using Finset.induction_on with
    | empty => simpa using (Relation.ReflTransGen.refl (r:=Move (fun i (z : V → A) => z i)) (a:=x))
    | @insert i S _ ih =>
        apply Relation.ReflTransGen.tail ih
        exact ⟨i,fun j hj => by simp [hj]⟩
  simpa using aux univ

theorem exterior_loss {μ ρ : (V → A) → ℝ} (h : Supported ρ μ) (i : V) (a : A) :
    residual (fun j (x : V → A) => x j) ρ μ {i} =
      kl ρ (refresh (fun x => update x i a) ρ μ) := by
  unfold EntropyBridge.residual
  apply congrArg (kl ρ)
  refine Partition.same_refresh h _ _ fun x y _ _ => ?_
  constructor
  · intro he
    funext j
    by_cases hj : j = i
    · subst j; exact (update_self i a x).trans (update_self i a y).symm
    · simp only [update_of_ne hj]; simpa [outside,hj] using congrFun he j
  · intro he
    funext j
    by_cases hj : j = i
    · simp [outside,hj]
    · have hh : x j = y j := by simpa [hj] using congrFun he j
      simp [outside,hj,hh]

theorem initial_bound {μ : (V → A) → ℝ} (hpos : ∀ x, 0 < μ x)
    (hμ : ∑ x, μ x = 1) (a : A) :
    ∃ C : ℝ, 1 ≤ C ∧ Terminal.Weighted μ a (fun _ => C) := by
  obtain ⟨C, _, hc⟩ := finite_bound _ hpos hμ product_path
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro ρ h hn
  simp_rw [← exterior_loss h, ← mul_sum]
  exact (hc ρ h hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (sum_nonneg fun i _ => local_nonneg _ h i))

end Live
