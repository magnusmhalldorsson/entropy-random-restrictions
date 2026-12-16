import Global

/-!
# Feasible pinnings of a finite reference law

All conditional laws are represented on the original state space. A
zero-probability exterior assignment is excluded from the family.
-/
noncomputable section
namespace Global
open EntropyBridge Finset

variable {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X] {μ π : Ω → ℝ} {S U : Finset ι} {v : ι → Ω → X}

/-- A feasible pinning outside S. -/
def Pin (v : ι → Ω → X) (μ : Ω → ℝ) (S : Finset ι) (π : Ω → ℝ) : Prop :=
  ∃ y, 0 < marginal (outside v S) μ y ∧ π = given (outside v S) μ y

omit [Fintype X] in
theorem pin_root (v : ι → Ω → X) (hn : ∑ x, μ x = 1) :
    Pin v μ univ μ := by
  let y : ι → Option X := fun _ => none
  have he (x : Ω) : outside v univ x = y := by
    funext i
    simp [outside, y]
  have hm : marginal (outside v univ) μ y = 1 := by
    simp [marginal, he, hn]
  exact ⟨y, hm.symm ▸ zero_lt_one, by funext x; simp [given, he, hm]⟩

omit [Fintype X] in
theorem pin_norm (hp : Pin v μ S π) : ∑ x, π x = 1 := by
  obtain ⟨y, hy, rfl⟩ := hp
  exact given_sum _ _ hy

omit [Fintype X] in
theorem pin_nonneg (hμ : ∀ x, 0 ≤ μ x) (hp : Pin v μ S π) (x : Ω) : 0 ≤ π x := by
  obtain ⟨y, hy, rfl⟩ := hp
  unfold given
  split
  · exact div_nonneg (hμ _) hy.le
  · exact le_rfl

omit [Fintype X] in
theorem pin_fixed (hp : Pin v μ S π) (x z : Ω) (hx : 0 < π x) (hz : 0 < π z) :
    outside v S x = outside v S z := by
  obtain ⟨y, hy, rfl⟩ := hp
  have he (a : Ω) (ha : 0 < given (outside v S) μ y a) : outside v S a = y := by
    by_contra! h
    simp [given, h] at ha
  exact (he x hx).trans (he z hz).symm

/-- Conditioning on a finer observation after a coarser one is equivalent
to conditioning on the finer one directly, on each feasible fibre. -/
theorem refine_given {I J : Type*} [DecidableEq I] [DecidableEq J]
    (f : Ω → I) (g : Ω → J) (s : J → I) (he : s ∘ g = f)
    {i : I} {j : J} (hi : 0 < marginal f μ i)
    (hj : 0 < marginal g (given f μ i) j) :
    0 < marginal g μ j ∧ given g (given f μ i) j = given g μ j := by
  have hs : s j = i := by
    by_contra! h
    have hz : marginal g (given f μ i) j = 0 := by
      apply sum_eq_zero
      intro x hx
      have hx' : f x ≠ i := by rw [← he, Function.comp_apply, (mem_filter.mp hx).2]; exact h
      simp [given, hx']
    exact hj.ne' hz
  have hf (x : Ω) (hx : g x = j) : f x = i := by rw [← he, Function.comp_apply, hx, hs]
  have hm : marginal g (given f μ i) j = marginal g μ j / marginal f μ i := by
    change (∑ x with g x = j, given f μ i x) =
      (∑ x with g x = j, μ x) / marginal f μ i
    rw [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    exact fun x hx => by rw [given, if_pos (hf x (mem_filter.mp hx).2), div_eq_mul_inv]
  rw [hm] at hj
  refine ⟨(div_pos_iff_of_pos_right hi).mp hj, ?_⟩
  funext x
  change (if g x = j then given f μ i x / marginal g (given f μ i) j else 0) = (if g x = j then μ x / marginal g μ j else 0)
  rw [hm]
  by_cases hx : g x = j
  · rw [if_pos hx, if_pos hx, given, if_pos (hf x hx), div_div_div_cancel_right₀ hi.ne']
  · simp [hx]

omit [Fintype X] in
theorem pin_closed (hp : Pin v μ S π) (hu : U ⊆ S) {y : ι → Option X}
    (hy : 0 < marginal (outside v U) π y) :
    Pin v μ U (given (outside v U) π y) := by
  obtain ⟨z, hz, rfl⟩ := hp
  exact ⟨y, refine_given _ _ _ (project_outside v hu) hz hy⟩

/-- Specialisation of the global induction to all feasible pinnings of μ. -/
theorem pinned_tensorisation (v : ι → Ω → X) (μ : Ω → ℝ) {θ γ B : ℝ}
    (hθ : 0 < θ) (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ B)
    (tests : ∀ S π, Pin v μ S π → Test v S π θ γ B) :
    ∀ S π, Pin v μ S π → AT v S π (max 1 (B / ((1 - γ) * θ))) :=
  tensorisation v (Pin v μ) hθ hγ hγ' hB (fun _ _ hp => pin_norm hp) tests
    (fun _ _ hp _ hu _ hy => pin_closed hp hu.1 hy)

end Global
