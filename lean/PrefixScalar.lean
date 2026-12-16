import CellCost

/-!
# Scalar KL estimate for a prefix of a reveal order

The predicted marginal q uses the competitor's distribution on the
prefix and the reference conditional distribution of the target.
-/
noncomputable section
namespace Prefix
open LocalComparison Block EntropyBridge Finset

theorem gap_le_cost {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hs : 0 < u → 0 < w) :
    hell u w ≤ cost u w := by
  rcases hw.eq_or_lt with rfl | hp
  · have he := le_antisymm (not_lt.mp fun h => (lt_irrefl _) (hs h)) hu
    simp [cost,hell,he]
  · exact hell_le hu hp

theorem cost_scale {m : ℝ} (hm : 0 ≤ m) (u w : ℝ) :
    cost (m * u) (m * w) = m * cost u w := by
  rcases hm.eq_or_lt with rfl | hm
  · simp [cost]
  · rw [cost,cost,mul_div_mul_left _ _ hm.ne']
    ring

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {ρ π : Ω → ℝ}

def q (v : V → Ω → V) (ρ π : Ω → ℝ) (J : Finset V) (i a : V) :=
  ∑ x, ρ x * prob v π J i x a

theorem self_q (h : ∀ x, 0 ≤ ρ x) (v : V → Ω → V) (J : Finset V) (i a : V) :
    q v ρ ρ J i a = marginal (v i) ρ a := by
  let f := outside v J
  let H := fun x => if v i x = a then (1:ℝ) else 0
  have hh := Block.average f h H
  rw [marginal_test f ρ (fun y => ∑ x, given f ρ y x * H x)] at hh
  simpa only [H,f,mul_ite,mul_one,mul_zero,← sum_filter,q,prob,marginal] using hh

theorem marginal_scalar (h : Supported ρ π) (hρ : ∑ x, ρ x = 1) (_hπ : ∑ x, π x = 1)
    (v : V → Ω → V) (J : Finset V) (i a : V) (_hi : i ∈ J)
    {K : ℝ} (hK : 1 ≤ K)
    (amp : ∀ x, 0 < π x → prob v π J i x a ≤ K * marginal (v i) π a) :
    cost (marginal (v i) ρ a) (marginal (v i) π a) ≤
      3 * (∑ x, ρ x * cost (prob v ρ J i x a) (prob v π J i x a)) +
      factor (1/2) K * hell (q v ρ π J i a) (marginal (v i) π a) := by
  let u := fun x => ρ x * prob v ρ J i x a
  let w := fun x => ρ x * prob v π J i x a
  have hh (x : Ω) := p_support h v J i x
  have hs : Supported u w := by
    refine ⟨fun x => mul_nonneg (h.left x) ((hh x).left a),
      fun x => mul_nonneg (h.left x) ((hh x).right a),?_⟩
    intro x hx
    exact mul_pos (pos_of_mul_pos_left hx ((hh x).left a))
      ((hh x).support a (pos_of_mul_pos_right hx (h.left x)))
  have hd : (∑ x, w x) ≤ K * marginal (v i) π a := by
    refine le_trans (b := ∑ x, ρ x * (K * marginal (v i) π a)) (sum_le_sum ?_) ?_
    · intro x _
      unfold w
      rcases (h.left x).eq_or_lt with hx | hx
      · simp [← hx]
      exact mul_le_mul_of_nonneg_left (amp x (h.support x hx)) hx.le
    · rw [← sum_mul,hρ,one_mul]
  have hzero : (∑ x, w x) = 0 → (∑ x, u x) = 0 := by
    intro hz
    have eq := (sum_eq_zero_iff_of_nonneg (fun x _ => hs.right x)).mp hz
    exact sum_eq_zero fun x hx =>
      le_antisymm (not_lt.mp (fun hp => (hs.support x hp).ne' (eq x hx))) (hs.left x)
  have hb := scalar (s := 1/2) (by norm_num) hK
    (sum_nonneg (fun x _ => hs.left x)) (sum_nonneg (fun x _ => hs.right x))
    ((h.map (v i)).right a) hd hzero
  rw [show 1 + 1 / (1/2 : ℝ) = 3 by norm_num] at hb
  have ht := Symbol.log_sum hs univ
  have he : (∑ x, u x) = marginal (v i) ρ a := self_q h.left v J i a
  rw [he] at ht hb
  simp only [u,w,cost_scale (h.left _)] at ht
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) le_rfl)

end Prefix
