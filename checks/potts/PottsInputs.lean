import PottsPair

/-! # All four inputs of the bounded direct influence corollary
J is a symmetric upper bound, so it also bounds the entrywise maximum
of the two directional suprema. The last field records a consequence of
uniform entropic independence, separately from the four inputs. -/
open Finset EntropyBridge SpectralEntropy
open scoped Classical
noncomputable section
namespace WeightedPotts.Model
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {δ S η : ℝ} (M : Model G q δ S η)

structure DirectBounds {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X]
    [DecidableEq ι] [DecidableEq X] (v : ι → Ω → X) (μ : Ω → ℝ)
    (A L K r : ℝ) (J : ι → ι → ℝ) : Prop where
  norm : ∑ x, μ x = 1
  nonneg : ∀ x, 0 ≤ μ x
  separates : ∀ x y, (∀ i, v i x = v i y) → x = y
  row_constant : 1 ≤ L
  amp_constant : 1 ≤ K
  rate : 0 ≤ r ∧ r < 1
  diagonal : ∀ i, J i i = 0
  positive : ∀ i j, 0 ≤ J i j
  symmetric : ∀ i j, J i j = J j i
  rows : ∀ i, (∑ j, J i j) ≤ L
  direct : ∀ U π, Global.Pin v μ U π → ∀ i j, i ∈ U →
    ∀ x y, 0 < π x → 0 < π y → (∀ k, k ≠ i → k ≠ j → v k x = v k y) →
    Mixing.tv
      (marginal (v i) (given (outside v {i}) π (outside v {i} x)))
      (marginal (v i) (given (outside v {i}) π (outside v {i} y))) ≤ J i j
  domination : ∀ U π, Global.Pin v μ U π → Dominated v U π K
  pairs : ∀ U π, Global.Pin v μ U π → ∀ i ∈ U, ∀ j, i ≠ j → SmallTests.MaxCorr π (v i) (v j) r
  entropy : UniformEI v μ A
  retention : ∀ U π, Global.Pin v μ U π → ∀ p : ℝ, 0 < p → p ≤ 1 →
    ∀ ρ, Supported ρ π → (∑ x, ρ x = 1) →
      p ^ A * kl ρ π ≤ ∑ B, Independent.weight U p B * residual v ρ π B

theorem corollary_five_inputs : DirectBounds M.site M.law (EIconstant δ η)
    (max 1 (1/δ)) (amplification δ η) (pairRate δ η) M.influence where
  norm := M.law_sum
  nonneg x := (M.law_pos x).le
  separates := M.separates
  row_constant := le_max_left _ _
  amp_constant := amplification_ge_one M.delta M.eta
  rate := ⟨Real.sqrt_nonneg _, pairRate_lt M.delta M.eta⟩
  diagonal i := by simp [influence, loss]
  positive i j := div_nonneg (M.loss_bounds i j).1 M.slack.le
  symmetric := M.influence_symm
  rows i := (M.row_bound i).trans (le_max_right _ _)
  direct _ _ hp := M.direct hp
  domination := M.dominated
  pairs _ _ hp _ hi _ hij := pair_bound hp hi hij
  entropy := M.entropic_independence
  retention _ _ hp _ h h' _ := M.entropy_retention hp h h'

end WeightedPotts.Model
#print axioms WeightedPotts.Model.corollary_five_inputs
