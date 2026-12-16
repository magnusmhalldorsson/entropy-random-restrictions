import Criterion
import Proposition
import AmpUnit

/-!
# Theorem 1. Random restrictions and conditional influences

Only the reference law enters the local probability tests. The retention
inequality is required for each supported competitor. The conclusion is a
single uniform entropy bound over all feasible pinnings. The second theorem
counts individual random-scan heat-bath updates from any supported law.
-/
noncomputable section
namespace Master
open EntropyBridge Finset Criterion Block
variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X]

/-- Use the actual tests of the local comparison, including the spectral
radius and the bounds on the selected columns. -/
def localCheck : CheckType Ω ι X :=
  fun {B} _ _ v π R W =>
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (D : Cells B (ι → Option X) C) (t : Tests D v π), t.Caps R W

theorem sound : Sound (localCheck (Ω := Ω) (ι := ι) (X := X)) where
  nonneg := by
    intro B _ _ w π R W hc _ _ b
    obtain ⟨C, _, _, D, t, h⟩ := hc
    refine le_trans ?_ (h.2.1 b)
    have hs := t.s0
    split <;> first | exact le_rfl | positivity
  diagonal := by
    intro B _ _ w π R W hc _ _ b hb
    obtain ⟨C, _, _, D, t, h⟩ := hc
    refine le_trans ?_ (h.2.1 b)
    rw [if_pos hb]
    exact le_add_of_nonneg_right (div_nonneg zero_le_one t.s0.le)
  joint := by
    intro B _ _ w π ρ W hc hπ hv h hρ
    obtain ⟨C, _, _, D, t, ht⟩ := hc
    exact t.joint ht h hρ hπ hv
  drop := by
    intro B _ _ w π ρ k W hc _ _ h _
    obtain ⟨C, _, _, D, t, ht⟩ := hc
    exact t.single ht h

variable {θ γ Bstar : ℝ}

/-- Theorem 1, entropy conclusion, simultaneously for all pinnings. -/
theorem theorem_one (v : ι → Ω → X) (μ : Ω → ℝ)
    (hv : ∀ x y, (∀ i, v i x = v i y) → x = y) (hμ : ∀ x, 0 ≤ μ x)
    (hθ : 0 < θ) (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ Bstar)
    (tests : ∀ S π, Global.Pin v μ S π → Test localCheck v S π θ γ Bstar) :
    ∀ S π, Global.Pin v μ S π → Global.AT v S π (max 1 (Bstar / ((1 - γ) * θ))) :=
  Criterion.tensorisation localCheck sound v μ hv hμ hθ hγ hγ' hB tests

/-- Theorem 1, mixing conclusion with an explicit sufficient time.
The TV bound holds for all larger integer update counts as well. -/
theorem mixing_time {n : ℕ} (hn : 0 < n) (v : Fin n → Ω → X) (μ : Ω → ℝ)
    (hv : ∀ x y, (∀ i, v i x = v i y) → x = y)
    (hμ : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1)
    (hθ : 0 < θ) (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ Bstar)
    (tests : ∀ S π, Global.Pin v μ S π → Test localCheck v S π θ γ Bstar)
    {K c d : ℝ} (ha : Global.Amplify v μ K) (hc0 : 0 ≤ c) (hd : 0 ≤ d)
    (hg : Real.log K ≤ c*(n:ℝ)^d)
    {ρ : Ω → ℝ} (h : Supported ρ μ) (hρ : ∑ x, ρ x = 1)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) {t : ℕ}
    (ht : (4 + max 1 (Bstar / ((1 - γ) * θ)) * (2*c+d+5)) * n *
      Real.log (n/ε) ≤ (t : ℝ)) :
    Mixing.tv (Mixing.run (fun i => outside v {i}) μ ρ t) μ ≤ ε := by
  have hat := theorem_one v μ hv hμ hθ hγ hγ' hB tests univ μ (Global.pin_root v hm)
  exact Global.mixing_time hn (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hat hv
    ha (ha.one_le hn hm) hc0 hd hg h hρ hm he he' ht

end Master
