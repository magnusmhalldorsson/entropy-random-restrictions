import Mixing

/-! A deterministic schedule of single-site heat-bath refreshes in chronological order. -/
noncomputable section
namespace CoverMixing

open EntropyBridge

variable {Ω I : Type*} [Fintype Ω] [DecidableEq I] {n : ℕ}

def follow (f : Fin n → Ω → I) (μ ρ : Ω → ℝ) : List (Fin n) → Ω → ℝ
  | [] => ρ
  | i :: l => follow f μ (refresh (f i) ρ μ) l

end CoverMixing
