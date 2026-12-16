import CliqueSeparation
import PinnedClique

/-! Comparing probabilities under additional pinnings. A site is its own
abstention label. Labels outside the free set remain in the alphabet. -/
noncomputable section
namespace Clique.Range
open EntropyBridge Finset Block Function
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {W J : Finset V} {i j a : V} {x y : V → V} {R : ℝ}
local notation "N" => (Fintype.card V : ℝ)
local notation "α" => (R/N)

structure Small (V : Type) [Fintype V] (R : ℝ) : Prop where
  one : 1 ≤ R
  tiny : R/(Fintype.card V : ℝ) ≤ 1/256

theorem size (V : Type) [Fintype V] [Nonempty V] : 0 < (Fintype.card V : ℝ) := by
  exact_mod_cast Fintype.card_pos

variable (h : Small V R)
include h
omit [DecidableEq V] [Nonempty V] in
theorem pos : 0 < R := zero_lt_one.trans_le h.one
omit [DecidableEq V] in
theorem rn : R ≤ N := (div_le_one (size V)).mp (h.tiny.trans (by norm_num))
omit [DecidableEq V] in
theorem apos : 0 < α := div_pos (pos h) (size V)

theorem fibre (hi : i ∈ J) (hj : J ⊆ W) (he : ∀ b ∉ W, y b = x b)
    (a : V) (ha : a ∈ W → a ∉ J → y a ≠ i) :
    1+(R-1)*incoming R J i y a ≤ 2*(1+(R-1)*incoming R W i x a) := by
  have hz := mul_nonneg (sub_nonneg.mpr h.one) (incoming_bounds R W i x a).1
  by_cases hw : a ∈ W
  · by_cases hl : a ∈ J
    · have hp := mul_le_mul_of_nonneg_left ((identities h.one).small_incoming h.one hi y hl)
        (sub_nonneg.mpr h.one)
      rw [← mul_div_assoc, mul_one] at hp
      have hh : (R-1)/N ≤ 1 := (div_le_one (size V)).mpr (by linarith [rn h])
      linarith
    · have h0 : incoming R J i y a = 0 := by simp [incoming,hl,ha hw hl]
      rw [h0]; linarith
  · have hl : a ∉ J := fun e => hw (hj e)
    have eq : incoming R J i y a = incoming R W i x a := by
      simp [incoming,hw,hl,he a hw]
    rw [eq]; linarith

theorem self_le (hi : i ∈ J) (hj : J ⊆ W) (he : ∀ b ∉ W, y b = x b) :
    P R J i y i ≤ 2 * P R W i x i := by
  have E := identities (V:=V) h.one
  have m (b : V) : P R J i y i * P R W i x b ≤ 2 * P R W i x i * P R J i y b := by
    rw [E.choice (hj hi) x b, E.choice hi y b]
    have ha : 1+(R-1)*incoming R W i x b ≤ 2*(1+(R-1)*incoming R J i y b) := by
      by_cases hb : b ∈ W
      · have hz := mul_nonneg (sub_nonneg.mpr h.one) (incoming_bounds R J i y b).1
        have hp := mul_le_mul_of_nonneg_left (E.small_incoming h.one (hj hi) x hb) (sub_nonneg.mpr h.one)
        rw [← mul_div_assoc, mul_one] at hp
        have hh : (R-1)/N ≤ 1 := (div_le_one (size V)).mpr (by linarith [rn h])
        linarith
      · have hl : b ∉ J := fun e => hb (hj e)
        have eq : incoming R J i y b = incoming R W i x b := by simp [incoming,hl,hb,he b hb]
        have hz := mul_nonneg (sub_nonneg.mpr h.one) (incoming_bounds R W i x b).1
        rw [eq]; linarith
    have ht := mul_le_mul_of_nonneg_left ha
      (mul_nonneg (prob_pos R hi y i).le (prob_pos R (hj hi) x i).le)
    linarith only [ht]
  have ht := sum_le_sum (s:=univ) (fun b _ => m b)
  simp only [← mul_sum, total_prob, mul_one] at ht
  exact ht

theorem option_le (hi : i ∈ J) (hj : J ⊆ W) (he : ∀ b ∉ W, y b = x b)
    (a : V) (ha : a ∈ W → a ∉ J → y a ≠ i) :
    P R J i y a ≤ 4 * P R W i x a := by
  have E := identities (V:=V) h.one
  rw [E.choice hi y a, E.choice (hj hi) x a]
  refine (mul_le_mul (self_le h hi hj he) (fibre h hi hj he a ha)
    (add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr h.one) (incoming_bounds _ _ _ _ _).1))
    (mul_nonneg (by norm_num) (prob_pos R (hj hi) x i).le)).trans_eq ?_
  ring

theorem amp (hi : i ∈ W) (x : V → V) (a : V) :
    P R {i} i x a ≤ 2*R * P R W i x a := by
  have E := identities (V:=V) h.one
  refine (E.compare_self h.one (mem_singleton_self i) x a).2.trans ?_
  have e := self_le h (mem_singleton_self i) (singleton_subset_iff.mpr hi) (x:=x) (y:=x) (by simp)
  have b := (E.compare_self h.one hi x a).1
  nlinarith only [mul_le_mul_of_nonneg_right e (pos h).le, mul_le_mul_of_nonneg_right b (pos h).le]

theorem direct (hi : i ∈ J) (hj : J ⊆ W) (he : ∀ b ∉ W, y b = x b)
    (hj' : j ∈ J) (hne : i ≠ j) (a : V) :
    |(R-1)*incoming R J j y i / (1+(R-1)*incoming R J j y i)| ≤ 2*P R W i x a * R := by
  have E := identities (V:=V) h.one
  have hk := mem_erase.mpr ⟨hne,hi⟩
  have hh : incoming R J j y i = P R (J.erase j) i (update y j j) i := by
    simp only [incoming, hne, if_false, hi, if_true]
    have e := E.choice hk (update y j j) j
    simpa [incoming,Ne.symm hne] using e
  have e := self_le h hk (Subset.trans (erase_subset _ _) hj) (x:=x) (y:=update y j j)
    (fun b hb => by rw [update_of_ne (show b ≠ j from fun e => hb (e.symm ▸ hj hj')),he b hb])
  have l := (E.compare_self h.one (hj hi) x a).1
  have z := mul_nonneg (sub_nonneg.mpr h.one) (incoming_bounds R J j y i).1
  rw [abs_of_nonneg (div_nonneg z (by linarith))]
  refine (div_le_self z (by linarith)).trans ?_
  rw [hh,mul_comm]
  exact mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr h.one)
    (mul_nonneg (by norm_num) (prob_pos R (hj hi) x a).le)
end Clique.Range
