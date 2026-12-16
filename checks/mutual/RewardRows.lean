import RewardInfluence
noncomputable section
namespace Clique.Range
open EntropyBridge Finset Block CliqueBounds.Bounds
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {S U J : Finset V} {i j a b : V} {x : V → V} {R : ℝ} {ν : (V → V) → ℝ}
local notation "N" => (Fintype.card V : ℝ)
local notation "α" => (R/N)

omit [Fintype V] [Nonempty V] in
theorem last_mem (i j a : V) (l : List V) (hj : j ∈ l ++ [a]) :
    a ∈ Order.remaining i j (l ++ [a]) := by
  induction l with
  | nil =>
    have he : j = a := by simpa using hj
    subst j; simp [Order.remaining]
  | cons k l ih =>
    rw [List.cons_append, Order.remaining]
    split
    · simp
    · next h => exact ih ((List.mem_cons.mp hj).resolve_left h)

omit [Fintype V] [Nonempty V] in
theorem ordered (hi : i ∈ U) (a : V) :
    ∃ o : Order U i, ∀ j ∈ U.erase i, a ∈ U → a ∈ o.J j := by
  by_cases ha : a ∈ U.erase i
  · let l := ((U.erase i).erase a).toList
    have hn : (l ++ [a]).Nodup := by
      simp [List.nodup_append,l,nodup_toList]; grind
    have eq : (l ++ [a]).toFinset = U.erase i := by
      simp [l, insert_erase ha]
    refine ⟨Order.ofList hi _ hn eq,fun j hj _ => last_mem i j a l ?_⟩
    simpa [← List.mem_toFinset,eq] using hj
  · let o := Order.ofList hi (U.erase i).toList (nodup_toList _) (toList_toFinset _)
    exact ⟨o, fun j hj h => by
      have he : a = i := by by_contra e; exact ha (mem_erase.mpr ⟨e,h⟩)
      rw [he]; exact o.target j hj⟩

def ctr (R : ℝ) (ν : (V → V) → ℝ) (S : Finset V) (o : Order U i) :=
  fun a j => centre v ν S (base R) i a (o.J j) j

theorem nn (R : ℝ) (x : V → V) : 0 ≤ law V R x := (law_pos R x).le

variable (h : Small V R) (hp : Global.Pin v (law V R) S ν)
include h
theorem sum_g (U : Finset V) (a : V) : ∑ j, g R U a j ≤ 3*R := by
  have hn := size V
  by_cases ha : a ∈ U
  · simp only [g,ha,true_and,sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul]
    field_simp; linarith
  · simp only [g,ha,false_and,if_false,zero_add,sum_const,card_univ,nsmul_eq_mul]
    have hr := pos h
    field_simp; linarith

include hp
theorem diff_le (o : Order U i) (hj : j ∈ U.erase i) (hx : 0 < ν x)
    (ha : a ∈ U ∩ S → a ∈ o.J j) (b : V) :
    changeAt v ν o (ctr R ν S o) a j x b ≤
      if i ∈ S ∧ j ∈ S ∧ b ∈ o.J j ∩ S then
        2 * P R (U ∩ S) i x a * f R (U ∩ S) i a j b else 0 := by
  have hi := o.target j hj
  have hj' := o.present j hj
  have hn := Ne.symm (mem_erase.mp hj).1
  have sub : o.J j ∩ S ⊆ U ∩ S := inter_subset_inter (o.subset j hj) (Subset.refl _)
  unfold changeAt diff ctr
  split
  · next hb =>
    rw [centre]
    split
    · next hw =>
      have hi' := mem_inter.mpr ⟨hi,hw.1⟩
      have hj'' := mem_inter.mpr ⟨hj',hw.2⟩
      rw [after_inter (nn R) hp hx i a b hb,prefix_obs hp hx]
      change |after v (law V R) _ i j x a b - after v (law V R) _ i j x a j| ≤ _
      rw [after_eq R hj'',after_eq R hj'']
      split
      · exact influence h ⟨sub,fun _ _ => rfl,fun hw hn' =>
          False.elim (hn' (mem_inter.mpr ⟨ha hw,(mem_inter.mp hw).2⟩))⟩ hi' hj'' hn b
      · next he =>
        change |P R _ i _ a - P R _ i _ a| ≤ 0
        rw [(identities h.one).inactive hj'' (fun hh => he ⟨hw.1,hw.2,hh⟩)
          (mem_erase.mpr ⟨hn,hi'⟩),sub_self,abs_zero]
    · next hw =>
      rw [if_pinned (nn R) hp hx hw a b hb,prob,sub_self,abs_zero, if_neg (fun e => hw ⟨e.1,e.2.1⟩)]
  · rw [abs_zero]
    split
    · next hw =>
      exact mul_nonneg (mul_nonneg (by norm_num) (prob_pos R (sub (mem_inter.mpr ⟨hi,hw.1⟩)) x a).le)
        (f0 h _ _ _ _ _)
    · exact le_rfl

theorem row (hi : i ∈ U) (o : Order U i) (a : V)
    (ha : ∀ j ∈ U.erase i, a ∈ U ∩ S → a ∈ o.J j) :
    Row v ν o (ctr R ν S o) a (1/8) := by
  intro x hx
  have hν := Global.pin_nonneg (nn R) hp
  have hz (J : Finset V) (j b : V) : 0 ≤ prob v ν J j x b := by
    rw [prob,marginal_given]
    exact div_nonneg (sum_nonneg fun y _ => hν y) (sum_nonneg fun y _ => hν y)
  refine (sum_le_sum fun j hj => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (diff_le h hp o hj hx (ha j hj) b) (hz _ _ _)).trans ?_
  by_cases his : i ∈ S
  · rw [prob_inter (nn R) hp hx]
    have hiw := mem_inter.mpr ⟨hi,his⟩
    have hc := (prob_pos R hiw x a).le
    have hn := size V
    let q := 2 * P R (U ∩ S) i x a
    have hq : 0 ≤ q := mul_nonneg (by norm_num) hc
    refine le_trans (b:=∑ j ∈ U.erase i, q*(4/N*g R (U ∩ S) a j)) ?_ ?_
    · refine sum_le_sum fun j hj => ?_
      by_cases hjS : j ∈ S
      · have hi' := mem_inter.mpr ⟨o.target j hj,his⟩
        have hj' := mem_inter.mpr ⟨o.present j hj,hjS⟩
        have p : Prefix (U ∩ S) (o.J j ∩ S) x x a :=
          ⟨inter_subset_inter (o.subset j hj) (Subset.refl _),fun _ _ => rfl,
           fun hw hh => False.elim (hh (mem_inter.mpr ⟨ha j hj hw,(mem_inter.mp hw).2⟩))⟩
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (f_avg h p hi' hj') hq)
        rw [mul_sum]
        refine sum_le_sum fun b _ => ?_
        rw [prob_inter (nn R) hp hx]
        split
        · change q * _ * _ ≤ q * (_ * _)
          exact le_of_eq (by unfold P; ring)
        · rw [zero_mul]
          exact mul_nonneg hq (mul_nonneg (prob_pos R hj' x b).le (f0 h _ _ _ _ _))
      · simp only [hjS,false_and,and_false,if_false,zero_mul,sum_const_zero]
        exact mul_nonneg hq (mul_nonneg (by positivity) (g0 h _ _ _))
    · rw [← mul_sum, ← mul_sum]
      have hg := (sum_le_univ_sum_of_nonneg (s:=U.erase i) fun j => g0 h (U ∩ S) a j).trans (sum_g h _ _)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 4/N)) hq).trans ?_
      change 2*P R (U ∩ S) i x a * _ ≤ 1/8 * P R (U ∩ S) i x a
      rw [show 4/N * (3*R) = 12*α by ring]
      exact (show 2*P R (U ∩ S) i x a * (12*α) = (24*α)*P R (U ∩ S) i x a by ring).le.trans
        (mul_le_mul_of_nonneg_right (by linarith [h.tiny]) hc)
  · simp only [his,false_and,if_false,zero_mul,sum_const_zero]
    exact mul_nonneg (by norm_num) (hz _ _ _)
end Clique.Range
