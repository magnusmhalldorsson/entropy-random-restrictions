import RewardSharp
noncomputable section
namespace Clique.Range
open Real Filter Topology Finset EntropyBridge
variable {R C δ n : ℝ}

theorem polynomial (hn : 2 ≤ n) (hr : 1 ≤ R) (hc : 1 ≤ C)
    (hbig : 8*C + 2 < log n)
    (hb : log (n-1) + max 0 (log n - log R) ≤ C * (2*log (n/R+2))) :
    R ≤ n^(1-1/(4*C)) := by
  have hn' : 0 < n := by linarith
  have hr' : 0 < R := by linarith
  have hc' : 0 < C := by linarith
  have h1 : log n - 1 ≤ log (n-1) := by
    have hm := log_le_log hn' (show n ≤ 2*(n-1) by linarith)
    rw [log_mul (by norm_num) (by linarith)] at hm
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let d := 1/(4*C)
  have hd : 0 < d := by unfold d; positivity
  have hp : 1 ≤ n^d := one_le_rpow (by linarith) hd.le
  by_contra! h
  change n^(1-d) < R at h
  rw [rpow_sub hn',rpow_one] at h
  have hh : n/R ≤ n^d := (div_le_iff₀ hr').mpr (by
    linarith [(div_lt_iff₀ (rpow_pos_of_pos hn' d)).mp h])
  have hl := log_le_log (by positivity : 0 < n/R+2) (show n/R+2 ≤ 3*n^d by linarith)
  rw [log_mul (by norm_num) (by positivity),log_rpow hn'] at hl
  have ht : log (n/R+2) ≤ 2+d*log n := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have eq : C*(2*(2+d*log n)) = 4*C+log n/2 := by unfold d; field_simp; ring
  linarith only [h1,hbig,hb,le_max_left 0 (log n - log R),eq,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) hc'.le]

theorem valid_range {n : ℕ} (pins : Bool) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hn : 256 ≤ (n:ℝ)^δ) (hr : 1 ≤ R) (hr' : R ≤ (n:ℝ)^(1-δ)) :
    Valid n R pins (constant δ) := by
  refine ⟨by unfold constant; positivity,?_⟩
  intro inst
  have m (S : Finset (Fin n)) (ν : (Fin n → Fin n) → ℝ)
      (hp : Global.Pin v (law (Fin n) R) S ν) :=
    tensorisation hd hd' (by simpa only [Fintype.card_fin] using hn)
      hr (by simpa only [Fintype.card_fin] using hr') hp
  exact ⟨m _ _ (Global.pin_root v (law_sum R)),fun _ => m⟩

theorem threshold (r : ℕ → ℝ) (pins : Bool) (hr : ∀ᶠ n in atTop, 1 ≤ r n) :
    (∃ C, ∀ᶠ n in atTop, Valid n (r n) pins C) ↔
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ n in atTop, r n ≤ (n:ℝ)^(1-δ) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  constructor
  · rintro ⟨C,hc⟩
    let B := max 1 C
    have hb : 1 ≤ B := le_max_left _ _
    have hb' : 0 < B := by linarith
    refine ⟨1/(4*B),by positivity,(div_lt_one (by positivity)).mpr (by linarith),?_⟩
    filter_upwards [hr,hc,hn.eventually_ge_atTop 2,
      (tendsto_log_atTop.comp hn).eventually_gt_atTop (8*B+2)] with n hR hv hs hl
    have hz : 0 ≤ log ((n:ℝ)/r n+2) := log_nonneg (by
      have hr' : 0 < r n := by linarith
      have ht : 0 ≤ (n:ℝ)/r n := by positivity
      linarith)
    exact polynomial hs hR hb hl ((endpoint_bound hs hR hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · rintro ⟨d,hd,hd',hpow⟩
    refine ⟨constant d,?_⟩
    filter_upwards [hr,hpow,((tendsto_rpow_atTop hd).comp hn).eventually_ge_atTop 256]
      with n hR hle hs using valid_range pins hd hd'.le hs hR hle
end Clique.Range
