import EntropyBridge

/-!
# Averaging the costs of retained sites over exterior assignments

Condition both distributions on the same exterior. When the free set of
a residual divergence is contained in the retained set, averaging over
that exterior with the competitor's probabilities recovers the original
residual divergence. This includes exteriors of zero probability.
-/
noncomputable section
namespace Global
open EntropyBridge Finset

variable {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X] {ρ π : Ω → ℝ}

theorem residual_nonneg (h : Supported ρ π) (v : ι → Ω → X) (T : Finset ι) :
    0 ≤ residual v ρ π T := by
  apply kl_nonneg (h.refresh_right (outside v T))
  rw [← marginal_sum (outside v T) ρ, ← marginal_sum (outside v T) (refresh _ ρ π),
    marginal_refresh h]

theorem residual_le (h : Supported ρ π) (v : ι → Ω → X) (heq : ∑ x, ρ x = ∑ x, π x)
    (T : Finset ι) : residual v ρ π T ≤ kl ρ π := by
  rw [kl_chain h (outside v T)]
  apply le_add_of_nonneg_left
  exact kl_nonneg (h.map _) (by rw [marginal_sum, marginal_sum, heq])

omit [Fintype Ω] [Fintype ι] [Fintype X] [DecidableEq X] in
theorem project_outside (v : ι → Ω → X) {T U : Finset ι} (htu : T ⊆ U) :
    (fun (z : ι → Option X) j => if j ∈ U then none else z j) ∘ outside v T =
      outside v U := by
  funext x j
  by_cases hj : j ∈ U
  · simp [outside, hj]
  · simp [outside, hj, show j ∉ T from fun ht => hj (htu ht)]

theorem average_residual (h : Supported ρ π) (v : ι → Ω → X) {T U : Finset ι}
    (htu : T ⊆ U) :
    (∑ y, marginal (outside v U) ρ y *
      residual v (given (outside v U) ρ y) (given (outside v U) π y) T) =
      residual v ρ π T := by
  let f := outside v U
  let g := outside v T
  let s := fun (z : ι → Option X) j => if j ∈ U then none else z j
  have hsg : s ∘ g = f := project_outside v htu
  have he (x y : Ω) : (f x, g x) = (f y, g y) ↔ g x = g y := by
    rw [Prod.mk.injEq]
    exact ⟨And.right, fun e => ⟨by rw [← hsg]; exact congrArg s e, e⟩⟩
  have hp := kl_refine h f g
  rw [kl_same_fibres h _ g he] at hp
  have hc := kl_chain h f
  rw [kl_conditional h f] at hc
  have ht := kl_chain h g
  have rem (y) : residual v (given f ρ y) (given f π y) T =
      kl (given f ρ y) (given f π y) -
        kl (marginal g (given f ρ y)) (marginal g (given f π y)) :=
    by unfold EntropyBridge.residual; change kl _ (refresh g _ _) = _; linarith only [kl_chain (h.given f y) g]
  change (∑ y, marginal f ρ y * residual v (given f ρ y) (given f π y) T) =
    kl ρ (refresh g ρ π)
  simp only [rem, mul_sub, sum_sub_distrib]
  linarith only [hc, hp, ht]

end Global
