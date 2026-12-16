import SIEnd
import Independent
import Master

/-! # Applying Proposition 8 to independent restrictions -/
noncomputable section
namespace SpectralEntropy
open EntropyBridge Finset

variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
    {v : ι → Ω → X} {μ π ρ : Ω → ℝ} {K T p γ B : ℝ} {S : Finset ι}

def exponent (K T : ℝ) := 1 + (1 + K / 2) * momentConstant K T

/-- After any feasible pinning, retain each free site with probability p.
Then at least a fraction p^A of the original KL remains in expectation. -/
theorem retention (hμ : ∀ x, 0 ≤ μ x) (hk : 1 ≤ K) (ht : 1 ≤ T)
    (hd : ∀ U σ, Global.Pin v μ U σ → Dominated v U σ K)
    (hsi : ∀ U σ, Global.Pin v μ U σ → Spectral v U σ T)
    (pin : Global.Pin v μ S π) (hp : 0 < p) (hp' : p ≤ 1)
    (h : Supported ρ π) (hn : ∑ x, ρ x = 1) :
    p ^ exponent K T * kl ρ π ≤
      ∑ U, Independent.weight S p U * residual v ρ π U :=
  Independent.retention (proposition_eight hμ hk ht hd hsi) pin hp hp' h hn

/-- Retention plus the remaining local tests and budgets gives the
tensorisation conclusion of the framework for all feasible pinnings. -/
theorem tensorisation (hv : ∀ x y, (∀ i, v i x = v i y) → x = y)
    (hμ : ∀ x, 0 ≤ μ x) (hk : 1 ≤ K) (ht : 1 ≤ T)
    (hd : ∀ U σ, Global.Pin v μ U σ → Dominated v U σ K)
    (hsi : ∀ U σ, Global.Pin v μ U σ → Spectral v U σ T)
    (hp : 0 < p) (hp' : p ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ B)
    (tests : ∀ U σ, Global.Pin v μ U σ →
      Independent.Test Master.localCheck v U σ (exponent K T) p γ B) :
    ∀ U σ, Global.Pin v μ U σ →
      Global.AT v U σ (max 1 (B / ((1 - γ) * p ^ exponent K T))) :=
  Independent.tensorisation Master.localCheck Master.sound v μ hv hμ
    (proposition_eight hμ hk ht hd hsi) hp hp' hγ hγ' hB tests

end SpectralEntropy
#print axioms SpectralEntropy.retention
#print axioms SpectralEntropy.tensorisation
