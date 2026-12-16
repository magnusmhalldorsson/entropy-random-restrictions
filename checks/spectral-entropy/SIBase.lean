import EntropyBridge

/-! # Inputs to the last step of the spectral independence argument -/
noncomputable section
namespace SpectralEntropy
open EntropyBridge Finset

variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]

def obs (v : ι → Ω → X) (S : Finset ι) (h : ι → X → ℝ) (x : Ω) : ℝ :=
  ∑ i ∈ S, h i (v i x)

def expect (π : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ x, π x * f x

def logMoment (π : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  Real.log (∑ x, π x * Real.exp (f x))

def energy (v : ι → Ω → X) (S : Finset ι) (π : Ω → ℝ) (h : ι → X → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ a, marginal (v i) π a * (h i a)^2

def BoundedMGF (v : ι → Ω → X) (S : Finset ι) (π : Ω → ℝ) (c : ℝ) : Prop :=
  ∀ h : ι → X → ℝ, (∀ i ∈ S, ∀ a, |h i a| ≤ 1) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    logMoment π (fun x => t * (obs v S h x - expect π (obs v S h))) ≤
      c * t^2 * energy v S π h / 4

def UpperMGF (v : ι → Ω → X) (S : Finset ι) (π : Ω → ℝ) (K : ℝ) : Prop :=
  ∀ g : ι → X → ℝ, (∀ i ∈ S, ∀ a, 0 ≤ g i a) →
    logMoment π (obs v S g) ≤
      K * ∑ i ∈ S, ∑ a, marginal (v i) π a * (Real.exp (g i a) - 1)

end SpectralEntropy
