import PottsProduct

/-! # Weighted list Potts laws satisfy uniform entropic independence -/
open Finset EntropyBridge SpectralEntropy
open scoped Classical
noncomputable section
namespace WeightedPotts.Model
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {δ S η : ℝ} (M : Model G q δ S η)

def EIconstant (δ η : ℝ) := exponent (amplification δ η) (1 / κ δ)

lemma positive_minorant (hd : 0 < δ) (he : 0 < η) :
    0 < κ δ * safety δ η ∧ κ δ * safety δ η ≤ 1 := by
  have hk : 0 < κ δ := by unfold κ; positivity
  have hb : 0 < safety δ η := Real.exp_pos _
  have hb' : safety δ η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact ⟨mul_pos hk hb, (mul_le_of_le_one_right hk.le hb').trans
    ((min_le_left _ _).trans (by norm_num))⟩

lemma amplification_ge_one (hd : 0 < δ) (he : 0 < η) : 1 ≤ amplification δ η :=
  (one_le_div (positive_minorant hd he).1).mpr (positive_minorant hd he).2

lemma variance_ge_one (hd : 0 < δ) : 1 ≤ 1 / κ δ := by
  have hk : 0 < κ δ := by unfold κ; positivity
  exact (one_le_div hk).mpr ((min_le_left _ _).trans (by norm_num))

/-- No conditional probability or spectral estimates are assumptions. -/
theorem entropic_independence : UniformEI M.site M.law (EIconstant δ η) :=
  proposition_eight (fun x => (M.law_pos x).le)
    (amplification_ge_one M.delta M.eta) (variance_ge_one M.delta)
    M.dominated M.spectral

theorem entropy_retention {U : Finset V} {π ρ : M.State → ℝ}
    (pin : Global.Pin M.site M.law U π) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (h : Supported ρ π) (hn : ∑ x, ρ x = 1) :
    p ^ EIconstant δ η * kl ρ π ≤
      ∑ B, Independent.weight U p B * residual M.site ρ π B :=
  Independent.retention M.entropic_independence pin hp hp' h hn

/-- The remaining obligation is the construction of the local tests and
their two expected charge bounds in Section 5. -/
theorem tensorisation_of_tests {p γ B : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ B)
    (tests : ∀ U π, Global.Pin M.site M.law U π →
      Independent.Test Master.localCheck M.site U π (EIconstant δ η) p γ B) :
    ∀ U π, Global.Pin M.site M.law U π →
      Global.AT M.site U π (max 1 (B / ((1 - γ) * p ^ EIconstant δ η))) :=
  Independent.tensorisation Master.localCheck Master.sound M.site M.law M.separates
    (fun x => (M.law_pos x).le) M.entropic_independence hp hp' hγ hγ' hB tests

end WeightedPotts.Model
#print axioms WeightedPotts.Model.entropic_independence
#print axioms WeightedPotts.Model.entropy_retention
