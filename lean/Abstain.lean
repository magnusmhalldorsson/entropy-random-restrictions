import ChoiceLaw
import Mixing

/-! At an abstaining configuration every one-site conditional is uniform. -/
noncomputable section
namespace Abstain
open ChoiceLaw EntropyBridge Real Function Finset

variable {V A : Type} [Fintype A] [Fintype V] [DecidableEq V] [DecidableEq A]

/-- The exterior fibre consists of all replacements of the one missing label. -/
theorem exterior_mass (x : V → A) (i : V) (w : (V → A) → ℝ) :
    marginal (fun y => update y i (x i)) w (update x i (x i)) =
      ∑ a, w (update x i a) := by
  have hset : (univ.filter (fun y : V → A => update y i (x i) = update x i (x i))) =
      univ.image (fun a => update x i a) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      refine ⟨y i, ?_⟩
      have he := congrArg (fun f : V → A => update f i (y i)) h
      simpa [update_idem] using he.symm
    · rintro ⟨a,rfl⟩
      simp [update_idem]
  unfold marginal
  rw [hset, sum_image]
  intro a _ b _ h
  simpa using congrFun h i

variable [Nonempty A]

/-- All choices not directed at a live neighbour count as abstentions here. -/
theorem local_cost (M : Model V A) {R : ℝ} (hR : 1 ≤ R)
    (x : V → A) (hx : ∀ j, ∀ k ∈ M.N j, x j ≠ M.label j k) (i : V) :
    kl (Mixing.point x) (refresh (fun y => update y i (x i)) (Mixing.point x) (M.prob R)) =
      log (Fintype.card A) := by
  have hz (j k : V) : M.X j k x = 0 := by
    have h : ¬ (k ∈ M.N j ∧ x j = M.label j k) := fun p => hx j k p.1 p.2
    simp [Model.X, h]
  have hr : M.row i x = 0 := by simp [Model.row, hz]
  have hn : GibbsEdge.incoming M.N M.X i x = 0 := by simp [GibbsEdge.incoming, hz]
  have hout : M.outside R i x = M.weight R x := by simp [Model.outside, Model.weight, hr]
  have hp : 0 < M.prob R x := div_pos (exp_pos _) (M.Z_pos R)
  let f := fun y : V → A => update y i (x i)
  have hm : marginal f (M.prob R) (f x) = M.prob R x * (Fintype.card A : ℝ) := by
    dsimp only [f]
    rw [exterior_mass]
    simp only [Model.prob, div_eq_mul_inv, ← sum_mul]
    rw [M.weight_sum hR, hn, hout]
    ring
  have hpoint : marginal f (Mixing.point x) (f x) = 1 := by
    unfold marginal
    rw [sum_eq_single x]
    · simp [Mixing.point]
    · intro y _ h
      simp [Mixing.point,h]
    · simp
  have hB : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hval : refresh f (Mixing.point x) (M.prob R) x = (Fintype.card A : ℝ)⁻¹ := by
    rw [refresh, hm, hpoint]
    field_simp
  rw [Mixing.point_kl, hval, log_inv, neg_neg]

end Abstain
