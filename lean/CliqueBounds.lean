import UniformColumns

/-!
# The input estimates for mutual preferences imply tensorisation

The block set and the alphabet have the same size n. Each option has a
separate cell, even when its recipient is already pinned. Such inputs have
zero influence. The bounds below hold for any order of the inner reveals.
-/
noncomputable section
namespace CliqueBounds
open EntropyBridge Finset LocalComparison Block

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
  {v : V → Ω → V} {π : Ω → ℝ} {R n : ℝ}
  {c : V → V → Finset V → V → (V → Option V) → ℝ}

omit [Fintype V] in
theorem L_nonneg (hR : 0 < R) (h : 0 < n) (d e : V × V) :
    0 ≤ L n R d e := by
  unfold L
  split_ifs <;> positivity

/-- Both row and column sums are R/n + 7R²/n. -/
theorem row_sum (hn : (Fintype.card V : ℝ) = n) (hR : 10000 ≤ R) (hc : R^3 = n)
    (i a : V) : ∑ j, ∑ b, L n R (i,a) (j,b) ≤ 8/R := by
  simp only [L, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
    nsmul_eq_mul, hn, ← mul_sum]
  have hp : 0 < R := by linarith
  rw [← hc]
  field_simp
  linarith

theorem col_sum (hn : (Fintype.card V : ℝ) = n) (hR : 10000 ≤ R) (hc : R^3 = n)
    (d : V × V) : ∑ z, L n R z d ≤ 8/R := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine le_trans (le_of_eq ?_) (row_sum hn hR hc d.2 d.1)
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [L, eq_comm]

def cells (V : Type) [Fintype V] [DecidableEq V] : Cells V V (V × V) where
  owner := Prod.fst
  letters d := {d.2}
  active U := univ.filter (fun d => d.1 ∈ U)
  free _ _ hd := (mem_filter.mp hd).2
  unique _ _ h _ hu hv := Prod.ext h ((mem_singleton.mp hu).symm.trans (mem_singleton.mp hv))

theorem empty_rest (U : Finset V) {i : V} (hi : i ∈ U) : rest (cells V) U i = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun a ha => ?_
  exact (mem_filter.mp ha).2 ⟨(i,a), by simp [tag, cells, hi]⟩

theorem col_at {j : V} {U : Finset V} (hj : j ∈ U) (b : V) (f : V × V → ℝ) :
    (∑ d, if tag (cells V) U j d ∧ b ∈ (cells V).letters d then f d else 0) = f (j,b) := by
  rw [sum_eq_single (j,b)]
  · simp [tag, cells, hj]
  · intro d _ hne
    exact if_neg fun hd => hne (Prod.ext hd.1.2 (mem_singleton.mp hd.2).symm)
  · simp

/-- The three probability estimates concern only the reference law. -/
structure Bounds (v : V → Ω → V) (π : Ω → ℝ) (n R : ℝ)
    (c : V → V → Finset V → V → (V → Option V) → ℝ) : Prop where
  size : (Fintype.card V : ℝ) = n
  large : 10000 ≤ R
  cube : R^3 = n
  probRange : ∀ U, ∀ i ∈ U, ∀ x, 0 < π x → ∀ a,
    1/(n*R) ≤ prob v π U i x a ∧ prob v π U i x a ≤ R/n
  free : ∀ U, ∀ i ∈ U, ∀ x, 0 < π x → ∀ a ∈ U, prob v π U i x a ≤ 2/n
  change : ∀ J, ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x, 0 < π x → ∀ a b,
    |after v π J i j x a b - c i a J j (outside v J x)| ≤
      if b ∈ J then L n R (i,a) (j,b) else 0

namespace Bounds
variable (bds : Bounds v π n R c)
include bds

theorem pos : 0 < R := by linarith [bds.large]

theorem size_pos : 0 < n := by
  rw [← bds.cube]
  have hr := bds.pos
  positivity

theorem amp (U : Finset V) (i : V) (hi : i ∈ U) (x : Ω) (hx : 0 < π x) (a : V) :
    prob v π {i} i x a ≤ R^2 * prob v π U i x a := by
  have hr := bds.pos
  have hn := bds.size_pos
  refine (bds.probRange {i} i (mem_singleton_self _) x hx a).2.trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (bds.probRange U i hi x hx a).1 (sq_nonneg R)))
  field_simp

variable {U : Finset V} {i : V}

theorem change_at (o : Order U i) {j : V} (hj : j ∈ U.erase i) {x : Ω}
    (hx : 0 < π x) (a b : V) :
    changeAt v π o (fun a j => c i a (o.J j) j) a j x b ≤
      if b ∈ o.J j then L n R (i,a) (j,b) else 0 := by
  have hm := (bds.probRange (o.J j) j (o.present j hj) x hx b).1
  have hp : 0 < prob v π (o.J j) j x b :=
    lt_of_lt_of_le (one_div_pos.mpr (mul_pos bds.size_pos bds.pos)) hm
  rw [changeAt, diff, if_pos hp]
  exact bds.change _ _ (o.target j hj) _ (o.present j hj) (Ne.symm (mem_erase.mp hj).1) _ hx a b

theorem input (o : Order U i) {j : V} (hj : j ∈ U.erase i) {x : Ω}
    (hx : 0 < π x) (a b : V) :
    changeAt v π o (fun a j => c i a (o.J j) j) a j x b * prob v π (o.J j) j x b ≤
      L n R (i,a) (j,b) * (2/n) := by
  have hm := (bds.probRange (o.J j) j (o.present j hj) x hx b).1
  have hp : 0 ≤ prob v π (o.J j) j x b :=
    le_trans (one_div_pos.mpr (mul_pos bds.size_pos bds.pos)).le hm
  refine (mul_le_mul_of_nonneg_right (bds.change_at o hj hx a b) hp).trans ?_
  split
  · next hb =>
      exact mul_le_mul_of_nonneg_left (bds.free _ j (o.present j hj) x hx b hb)
        (L_nonneg bds.pos bds.size_pos _ _)
  · rw [zero_mul]
    exact mul_nonneg (L_nonneg bds.pos bds.size_pos _ _) (div_nonneg (by norm_num) bds.size_pos.le)

theorem row (hi : i ∈ U) (o : Order U i) (a : V) :
    Row v π o (fun a j => c i a (o.J j) j) a 16 := by
  intro x hx
  have hn := bds.size_pos
  have hr := bds.pos
  calc
    _ ≤ ∑ j ∈ U.erase i, ∑ b, L n R (i,a) (j,b) * (2/n) :=
      sum_le_sum fun j hj => sum_le_sum fun b _ => bds.input o hj hx a b
    _ ≤ ∑ j, ∑ b, L n R (i,a) (j,b) * (2/n) :=
      sum_le_univ_sum_of_nonneg fun j => sum_nonneg fun b _ =>
        mul_nonneg (L_nonneg hr hn _ _) (by positivity)
    _ ≤ 8/R * (2/n) := by
      simp_rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (row_sum bds.size bds.large bds.cube i a) (by positivity)
    _ = 16 * (1/(n*R)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bds.probRange U i hi x hx a).1 (by norm_num)

def test : Tests (cells V) v π where
  L := L n R
  H := fun _ _ => 0
  w := 16
  s := 1/2
  K := R^2
  L0 := L_nonneg bds.pos bds.size_pos
  H0 := fun _ _ => le_rfl
  w0 := by norm_num
  s0 := by norm_num
  K1 := by nlinarith [bds.large]
  amp := bds.amp
  cell := by
    intro U d hd
    obtain ⟨i,a⟩ := d
    have hi : i ∈ U := (mem_filter.mp hd).2
    let o := Order.ofList hi (U.erase i).toList (nodup_toList _) (toList_toFinset _)
    change Group _ _ _ U i {a} 16 _
    refine ⟨o, (fun a j => c i a (o.J j) j), ?_, ?_⟩
    · exact fun b _ => bds.row hi o b
    · intro j hj x hx b
      rw [sum_singleton, col_at (o.present j hj)]
      refine (bds.change_at o hj hx a b).trans ?_
      split
      · exact le_rfl
      · exact L_nonneg bds.pos bds.size_pos _ _
  residualGroup := by
    intro U i hi
    rw [empty_rest U hi]
    let o := Order.ofList hi (U.erase i).toList (nodup_toList _) (toList_toFinset _)
    refine ⟨o, (fun _ _ _ => 0), ?_, ?_⟩
    · simp
    · simp

theorem scale (d : V × V) : (2 + 16*(16:ℝ)) * (∑ z, L n R z d) ≤ 3000/R := by
  refine (mul_le_mul_of_nonneg_left (col_sum bds.size bds.large bds.cube d)
    (by norm_num : (0:ℝ) ≤ 2+16*16)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) bds.pos.le

theorem small_T (d : V × V) : ∑ z, bds.test.T z d ≤ 3000/R := by
  unfold Tests.T
  rw [← mul_sum]
  exact bds.scale d

theorem small_U (d : V × V) : ∑ i, bds.test.U₀ i d ≤ 3000/R := by
  change (∑ i, (2+16*(16:ℝ)) *
      ((∑ z : V × V, if z.1 = i then L n R z d else 0) + 0)) ≤ _
  simp only [add_zero, ← mul_sum]
  rw [sum_comm]
  simpa using bds.scale d

theorem large_enough : 2*(3000/R) ≤ 3/4 := by
  rw [← mul_div_assoc, div_le_iff₀ bds.pos]
  linarith only [bds.large]

theorem constant :
    1+1/bds.test.s + 2*(3000/R)*factor bds.test.s bds.test.K/(1-2*(3000/R)) ≤ 150000 := by
  have hr := bds.pos
  have hf : factor bds.test.s bds.test.K = 6*R := by
    change factor (1/2) (R^2) = _
    rw [factor, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
    ring
  rw [hf]
  change 1+1/(1/2 : ℝ) + _ ≤ _
  have hh := bds.large_enough
  have he : 2*(3000/R)*(6*R) = 36000 := by field_simp; ring
  rw [he, ← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0 < 1-2*(3000/R))]
  linarith

theorem at_bound (hπ : ∑ x, π x = 1)
    (hv : ∀ x y, 0 < π x → 0 < π y → (∀ i, v i x = v i y) → x = y) :
    Global.AT v univ π 150000 := by
  have ht := bds.test.uniform_AT hπ hv bds.small_T bds.small_U
    (lt_of_le_of_lt bds.large_enough (by norm_num)) (div_nonneg (by norm_num) bds.pos.le)
  intro ρ h hn
  exact (ht ρ h hn).trans (mul_le_mul_of_nonneg_right bds.constant (Global.cost_nonneg h v _))
end Bounds

theorem upper (hπ : ∑ x, π x = 1)
    (hv : ∀ x y, 0 < π x → 0 < π y → (∀ i, v i x = v i y) → x = y)
    (hn : (Fintype.card V : ℝ) = n) (hR : 10000 ≤ R) (hc : R^3 = n)
    (c : V → V → Finset V → V → (V → Option V) → ℝ)
    (hp : ∀ U, ∀ i ∈ U, ∀ x, 0 < π x → ∀ a,
      1/(n*R) ≤ prob v π U i x a ∧ prob v π U i x a ≤ R/n)
    (ha : ∀ U, ∀ i ∈ U, ∀ x, 0 < π x → ∀ a ∈ U, prob v π U i x a ≤ 2/n)
    (hd : ∀ J, ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x, 0 < π x → ∀ a b,
      |after v π J i j x a b - c i a J j (outside v J x)| ≤
        if b ∈ J then L n R (i,a) (j,b) else 0) :
    Global.AT v univ π 150000 :=
  Bounds.at_bound ⟨hn, hR, hc, hp, ha, hd⟩ hπ hv

end CliqueBounds
