import LiveGraph

/-!
# Restriction of the actual mutual-choice law

The child of a deletion uses the conditional law on the other sites at
the specified value. After abstentions the child is exactly the Gibbs law
on the induced graph. A point mass at the abstentions has the analogous
restriction, and its charge is an explicit multiple of the coefficient sum.
-/
noncomputable section
namespace Live
open ChoiceLaw EntropyBridge Finset Real
variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]

def extend (S : Finset V) (z : V → A) (x : S → A) (i : V) :=
  if h : i ∈ S then x ⟨i,h⟩ else z i

def restrict (S : Finset V) (x : V → A) : S → A := fun i => x i

def pin (μ : (V → A) → ℝ) (S : Finset V) (z : V → A) (x : S → A) :=
  μ (extend S z x) / ∑ y, μ (extend S z y)

def abstains (M : Model V A) (x : V → A) :=
  ∀ i, ∀ j ∈ M.N i, x i ≠ M.label i j

variable (M : Model V A) (S : Finset V) (x : V → A)

omit [Fintype V] in
theorem abstain_sub (hx : abstains M x) :
    abstains (induce M S) (restrict S x) :=
  fun i j h => hx i j (mem_subtype.mp h)

omit [Fintype V] [Fintype A] in
theorem extend_agree (i : S) (y : S → A) : extend S x y i = y i := by
  simp [extend, i.property]

variable [DecidableEq A]

theorem count_pin (hx : abstains M x) (y : S → A) :
    M.count (extend S x y) = (induce M S).count y := by
  let w := extend S x y
  have hout (i : V) (hi : i ∉ S) (j : V) : M.X i j w = 0 := by
    have hn : ¬(j ∈ M.N i ∧ w i = M.label i j) := by
      rintro ⟨hj,hw⟩
      exact hx i j hj (by simpa [w,extend,hi] using hw)
    exact if_neg hn
  have hin (i j : S) : M.X i j w = (induce M S).X i j y := by
    simp [Model.X,w,extend_agree,induce]
  change (∑ i, M.row i w) = ∑ i, (induce M S).row i y
  rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [Model.row,hout i hi]),
      sum_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro i _
  unfold Model.row
  rw [← sum_subset (subset_univ S) (fun j _ hj => by simp [hout j hj]),
      sum_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl)]
  exact sum_congr rfl fun j _ => by rw [hin,hin]

variable [Nonempty A]

theorem prob_pin (hx : abstains M x) (R : ℝ) :
    pin (M.prob R) S x = (induce M S).prob R := by
  funext y
  have he (z : S → A) : M.weight R (extend S x z) = (induce M S).weight R z := by
    simp only [Model.weight,count_pin M S x hx]
  unfold pin
  simp only [Model.prob, he]
  have hh (f : (↥S → A) → ℝ) (c : ℝ) : (∑ z, f z / c) = (∑ z, f z) / c := by simp only [div_eq_mul_inv, ← sum_mul]
  rw [hh, div_div_div_cancel_right₀ (M.Z_pos R).ne']
  rfl

omit [DecidableEq A] [Fintype A] [Nonempty A] [Fintype V] in
theorem extend_restrict (y : S → A) : extend S x y = x ↔ y = restrict S x := by
  constructor
  · intro h
    funext i
    rw [← extend_agree S x i y, h]; rfl
  · rintro rfl
    funext i
    by_cases hi : i ∈ S <;> simp [extend,restrict,hi]

omit [Nonempty A] in
theorem point_pin :
    pin (Mixing.point x) S x = Mixing.point (restrict S x) := by
  funext y
  simp [pin,Mixing.point,extend_restrict]

def loss (x : V → A) (μ ρ : (V → A) → ℝ) (C : V → ℝ) :=
  ∑ i, C i * kl ρ (refresh (fun y => Function.update y i (x i)) ρ μ)

theorem loss_equal (hx : abstains M x) {R : ℝ} (hR : 1 ≤ R) (C : V → ℝ) :
    loss x (M.prob R) (Mixing.point x) C = (∑ i, C i) * log (Fintype.card A) := by
  unfold loss
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by rw [Abstain.local_cost M hR x hx i]

omit [Nonempty A] in
theorem point_marg (i : V) (a : A) :
    marginal (fun y => y i) (Mixing.point x) a = if a = x i then 1 else 0 := by
  unfold marginal
  rw [sum_filter,sum_eq_single x]
  · simp [Mixing.point,eq_comm]
  · intro y _ hy
    simp [Mixing.point,hy]
  · simp

end Live
