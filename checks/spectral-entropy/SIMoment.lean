import SICharge

/-! # Uniform bounded exponential moments from pinned spectral independence -/
noncomputable section
namespace SpectralEntropy
open EntropyBridge Finset
variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
    {v : ι → Ω → X} {μ π : Ω → ℝ} {K T : ℝ} {S : Finset ι}

theorem spectral_mgf (hμ : ∀ x, 0 ≤ μ x) (hp : Global.Pin v μ S π)
    (hk : 1 ≤ K) (ht : 1 ≤ T)
    (hd : ∀ U σ, Global.Pin v μ U σ → Dominated v U σ K)
    (hsi : ∀ U σ, Global.Pin v μ U σ → Spectral v U σ T) :
    BoundedMGF v S π (momentConstant K T) := by
  intro h hh t ht0 ht1
  let H := obs v S h
  let F := fun x => t * (H x - expect π H)
  let b := fun i => momentConstant K T * t^2 / 4 *
    ∑ a, marginal (v i) π a * (h i a)^2
  have hπ := Global.pin_nonneg hμ hp
  have hn := Global.pin_norm hp
  have htest (x y : Ω) (he : ∀ i, v i x = v i y) : H x = H y := by
    unfold H obs
    exact sum_congr rfl fun i _ => by rw [he i]
  have hb (U : Finset ι) : (∑ i ∈ U, b i) = momentConstant K T * t^2 * energy v U π h / 4 := by
    unfold b energy
    rw [← mul_sum]
    ring
  have hsum (U) (hu : U ⊆ S) (σ) (hs : Global.Pin v μ U σ) (hs' : Global.Pin v π U σ) :
      (∑ i ∈ U, charge H t σ (tilt σ F) (v i)) ≤ ∑ i ∈ U, b i := by
    have hσ := Global.pin_nonneg hμ hs
    have hτ := Global.pin_norm hs
    rw [hb]
    exact charge_sum hπ hσ (tilt_support hσ hτ F) (tilt_norm hσ hτ F) hs' hu
      (hd _ _ hp) (hsi _ _ hs) hk ht
      (tilt_ratio hσ hτ (hd _ _ hs) hk h hh hu ht0 ht1 (expect π H)) h t
  have hg := reveal_gap hμ hp H htest F b t hsum
  rw [hb] at hg
  have he : expect (tilt π F) F = t * (expect (tilt π F) H - expect π H) := by
    change (∑ x, tilt π F x * (t * (H x - expect π H))) = _
    simp_rw [mul_left_comm (tilt π F _) t, mul_sub]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_mul, tilt_norm hπ hn, one_mul]
    rfl
  change logMoment π F ≤ _
  rw [tilt_identity hπ hn F, he]
  exact hg

end SpectralEntropy
#print axioms SpectralEntropy.spectral_mgf
