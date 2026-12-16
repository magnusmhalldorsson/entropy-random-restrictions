import RewardScale
noncomputable section
namespace Clique.Range
open EntropyBridge Finset Block Function
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {W J : Finset V} {i j a b : V} {x y : V → V} {R : ℝ}
local notation "N" => (Fintype.card V : ℝ)
local notation "α" => (R/N)

def g (R : ℝ) (W : Finset V) (a j : V) := (if a ∈ W ∧ j = a then R else 0) + 2*(R/N)
def f (R : ℝ) (W : Finset V) (i a j b : V) :=
  (if b = i then g R W a j else 0) + 4*(R/N)/N * g R W a b

structure Prefix (W J : Finset V) (x y : V → V) (a : V) : Prop where
  sub : J ⊆ W
  eq : ∀ k ∉ W, y k = x k
  guard : a ∈ W → a ∉ J → y a = a

omit [Fintype V] [Nonempty V] in
theorem Prefix.next (p : Prefix W J x y a) (hj : j ∈ J) :
    Prefix W (J.erase j) x (update y j j) a where
  sub := Subset.trans (erase_subset _ _) p.sub
  eq k hk := by
    rw [update_of_ne (show k ≠ j from fun e => hk (e.symm ▸ p.sub hj)),p.eq k hk]
  guard hw ha := by
    by_cases e : a = j
    · subst a; exact update_self _ _ _
    rw [update_of_ne e, p.guard hw (fun h => ha (mem_erase.mpr ⟨e,h⟩))]

variable (h : Small V R)
include h

omit [Nonempty V] in
theorem gmin (W : Finset V) (a j : V) : 2*α ≤ g R W a j := by
  unfold g; split <;> linarith [h.one]
omit [Nonempty V] in
theorem g0 (W : Finset V) (a j : V) : 0 ≤ g R W a j :=
  (mul_nonneg (by norm_num) (div_nonneg (pos h).le (by positivity))).trans (gmin h W a j)
theorem f0 (W : Finset V) (i a j b : V) : 0 ≤ f R W i a j b := by
  have z := g0 h W a b
  have ha := apos h
  have hn := size V
  exact add_nonneg (by split; exact g0 h _ _ _; exact le_rfl) (by positivity)

theorem avg (p : Prefix W J x y a) (hj : j ∈ J) :
    ∑ b, P R J j y b * g R W a b ≤ 4*α := by
  have E := identities (V:=V) h.one
  by_cases hw : a ∈ W
  · have hb : P R J j y a ≤ 2/N := by
      by_cases ha : a ∈ J
      · exact E.free_bound h.one (rn h) hj y ha
      have he : a ≠ j := fun e => ha (e.symm ▸ hj)
      rw [E.choice hj y a, show incoming R J j y a = 0 by simp [incoming,ha,p.guard hw ha,he],
        mul_zero,add_zero,mul_one]
      exact (E.self_bounds h.one hj y).2.trans (div_le_div_of_nonneg_right (by norm_num) (size V).le)
    simp only [g,hw,true_and,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,
      if_true,← sum_mul,total_prob,one_mul]
    refine (add_le_add_right (mul_le_mul_of_nonneg_right hb (pos h).le) _).trans_eq ?_
    ring
  · simp only [g,hw,false_and,if_false,zero_add,← sum_mul,total_prob,one_mul]
    linarith [apos h]

theorem f_avg (p : Prefix W J x y a) (hi : i ∈ J) (hj : j ∈ J) :
    ∑ b, P R J j y b * f R W i a j b ≤ 4/N * g R W a j := by
  simp only [f,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,if_true,
    mul_left_comm (P R J j y _) (4*α/N),← mul_sum]
  have ha := apos h
  have hn := size V
  refine (add_le_add
    (mul_le_mul_of_nonneg_right ((identities h.one).free_bound h.one (rn h) hj y hi) (g0 h W a j))
    (mul_le_mul_of_nonneg_left (avg h p hj) (by positivity : 0 ≤ 4*α/N))).trans ?_
  have hs : 2*g R W a j + 16*α^2 ≤ 4*g R W a j := by nlinarith [h.tiny, gmin h W a j]
  convert div_le_div_of_nonneg_right hs hn.le using 1 <;> ring

theorem direct_part (p : Prefix W J x y a) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    |(R-1)*incoming R J j y i / (1+(R-1)*incoming R J j y i)| *
      |(if a = j then (1:ℝ) else 0) - P R (J.erase j) i (update y j j) a| ≤
    2*P R W i x a * g R W a j := by
  have hp := p.next hj
  have hk := mem_erase.mpr ⟨hne,hi⟩
  have hl := option_le h hk hp.sub hp.eq a (fun hw ha =>
    by rw [hp.guard hw ha]; exact fun e => ha (e.symm ▸ hk))
  have e := (identities h.one).multiplier h.one hj y hi
  have ht := mul_le_mul e hl (prob_pos R hk _ _).le (apos h).le
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans ?_
  rw [abs_of_pos (show 0 < P R _ _ _ _ from prob_pos R hk _ _),mul_add]
  by_cases ha : a = j
  · subst a
    simp only [g,p.sub hj, and_self, if_true,abs_one,mul_one]
    linarith only [direct h hi p.sub p.eq hj hne j,ht]
  · simp only [g,Ne.symm ha,ha,and_false,if_false,abs_zero,mul_zero,zero_add]
    linarith only [ht]

theorem influence (p : Prefix W J x y a) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) (b : V) :
    |P R (J.erase j) i (update y j b) a - P R (J.erase j) i (update y j j) a| ≤
      2*P R W i x a * f R W i a j b := by
  induction J using Finset.strongInductionOn generalizing j y b with
  | _ J ih =>
    have E := identities (V:=V) h.one
    have hk := mem_erase.mpr ⟨hne,hi⟩
    have hp := p.next hj
    have hc := (prob_pos R (p.sub hi) x a).le
    have hz := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc) (f0 h W i a j b)
    by_cases hb : b ∈ J.erase j
    · rw [E.tilt hj hb hk, abs_mul]
      by_cases e : i = b
      · subst b
        rw [if_pos rfl, f, if_pos rfl]
        have hn := size V
        have ha := apos h
        have hg := g0 h W a i
        exact (direct_part h p hi hj hne).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
      rw [if_neg e,abs_sub_comm]
      let z := update y j j
      let q := P R ((J.erase j).erase b) i (update z b b) a
      have ht : P R (J.erase j) i z a - q =
          ∑ k, P R (J.erase j) b z k * (P R ((J.erase j).erase b) i (update z b k) a - q) := by
        simp_rw [mul_sub]
        rw [sum_sub_distrib, tower_prob R hb, ← sum_mul, total_prob, one_mul]
      rw [ht,f,if_neg (Ne.symm e),zero_add]
      refine (mul_le_mul (E.multiplier h.one hj y (mem_erase.mp hb).2)
        (abs_sum_le_sum_abs _ _) (abs_nonneg _) (apos h).le).trans ?_
      have m := sum_le_sum (s:=univ) fun k _ =>
        mul_le_mul_of_nonneg_left (ih (J.erase j) (erase_ssubset hj) hp hk hb e k)
          (prob_pos R hb z k).le
      have az (k : V) : |P R (J.erase j) b z k| = P R (J.erase j) b z k := abs_of_pos (prob_pos R hb z k)
      simp only [abs_mul, az]
      simp only [mul_left_comm (prob v (law V R) (J.erase j) b z _) (2*P R W i x a),← mul_sum] at m
      refine (mul_le_mul_of_nonneg_left (m.trans (mul_le_mul_of_nonneg_left
        (f_avg h hp hk hb) (by positivity))) (apos h).le).trans_eq ?_
      ring
    · by_cases e : b = j
      · subst b; simpa only [sub_self,abs_zero] using hz
      rw [E.inactive hj (fun h' => hb (mem_erase.mpr ⟨e,h'⟩)) hk,sub_self,abs_zero]
      exact hz
end Clique.Range
