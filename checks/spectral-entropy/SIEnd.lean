import SIClipping
import SIUpper
import SIMoment
import Amplification

/-! # From the bounded moment estimate to uniform entropic independence -/
noncomputable section
namespace SpectralEntropy
open EntropyBridge Finset

variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
    {μ : Ω → ℝ} {c K T : ℝ}

/-- Exterior domination handles the large positive tests. -/
theorem uniform_of_mgf {v : ι → Ω → X}
    (hc : 2 ≤ c) (hk : 1 ≤ K)
    (hd : ∀ S π, Global.Pin v μ S π → Dominated v S π K)
    (hm : ∀ S π, Global.Pin v μ S π → BoundedMGF v S π c) :
    UniformEI v μ (1 + (1 + K / 2) * c) := by
  intro S y hy ρ hs hr
  have hp : Global.Pin v μ S (given (outside v S) μ y) := ⟨y,hy,rfl⟩
  exact clipping hs (Global.pin_norm hp) hr hc hk (hm _ _ hp)
    (upper_mgf hs.right (Global.pin_norm hp) (hd _ _ hp))


/-- Proposition 8. The hypotheses are imposed only on the reference law
under its feasible pinnings. T is the variance multiplier 1 + s.
The conclusion is the exact type used by Independent.retention. -/
theorem proposition_eight {v : ι → Ω → X}
    (hμ : ∀ x, 0 ≤ μ x) (hk : 1 ≤ K) (ht : 1 ≤ T)
    (hd : ∀ U σ, Global.Pin v μ U σ → Dominated v U σ K)
    (hsi : ∀ U σ, Global.Pin v μ U σ → Spectral v U σ T) :
    UniformEI v μ (1 + (1 + K / 2) * momentConstant K T) := by
  have hc : 2 ≤ momentConstant K T := by
    have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    unfold momentConstant
    have hk' : 1 ≤ K^2 := by nlinarith
    have ht' : 1 ≤ T^2 := by nlinarith
    exact (show (2:ℝ) ≤ 2 * Real.exp 2 by linarith).trans
      ((le_mul_of_one_le_right (by positivity) hk').trans
        (le_mul_of_one_le_right (by positivity) ht'))
  exact uniform_of_mgf hc hk hd (fun _ _ hp => spectral_mgf hμ hp hk ht hd hsi)

/-- The same result using the framework's amplification type on Fin n. -/
theorem amplify_to_EI {n : ℕ} {v : Fin n → Ω → X}
    (hμ : ∀ x, 0 ≤ μ x) (hk : 1 ≤ K) (ht : 1 ≤ T) (hd : Global.Amplify v μ K)
    (hsi : ∀ U σ, Global.Pin v μ U σ → Spectral v U σ T) :
    UniformEI v μ (1 + (1 + K / 2) * momentConstant K T) :=
  proposition_eight hμ hk ht hd hsi

end SpectralEntropy
#print axioms SpectralEntropy.proposition_eight
