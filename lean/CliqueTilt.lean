import CliqueLaw
noncomputable section
namespace Clique
open ChoiceLaw EntropyBridge Real Function Finset Block
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {U : Finset V} {i a k : V} {R : ℝ}

/-- The mass of the reciprocal-choice event, relative to the mass of the
abstaining fibre. If the other site is pinned its value is deterministic. -/
theorem incoming_mass (R : ℝ) (hi : i ∈ U) (x : V → V) (a : V) :
    (∑ y with outside v (U.erase i) y = outside v (U.erase i) (update x i i),
      law V R y * (if a ≠ i ∧ y a = i then (1 : ℝ) else 0)) =
    mass R (U.erase i) (update x i i) * incoming R U i x a := by
  by_cases h : a = i
  · simp [h, incoming]
  unfold incoming
  rw [if_neg h]
  by_cases ha : a ∈ U
  · have hf : a ∈ U.erase i := mem_erase.mpr ⟨h,ha⟩
    rw [if_pos ha, prob_mass R hf, mul_div_cancel₀ _ (mass_pos _ _ _).ne']
    simp only [mass, marginal, sum_filter, pin_iff hf, h, ne_eq, not_false_eq_true,
      true_and, mul_ite, mul_one, mul_zero]
    apply sum_congr rfl
    intro y _
    split <;> simp_all only [true_and, false_and, if_false]
  · rw [if_neg ha, mass, marginal, sum_mul]
    apply sum_congr rfl
    intro y hy
    have hh : y a = x a := (agree v U y x).mp ((pin_iff hi x y i).mp
      (mem_filter.mp hy).2).1 a ha
    simp [hh,h]

theorem mass_choice (hR : 1 ≤ R) (hi : i ∈ U) (x : V → V) (a : V) :
    mass R (U.erase i) (update x i a) =
    mass R (U.erase i) (update x i i) * (1 + (R-1) * incoming R U i x a) := by
  rw [mul_add, mul_one, mul_left_comm _ (R-1), ← incoming_mass R hi]
  simp only [mass, marginal, mul_sum, ← sum_add_distrib]
  symm
  refine sum_bij' (fun y _ => update y i a) (fun y _ => update y i i) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, pin_iff hi, clear hi, update_self, mem_univ, true_and, and_true]
    exact ((pin_iff hi x y i).mp (mem_filter.mp hy).2).1
  · intro y hy
    simp only [mem_filter, pin_iff hi, clear hi, update_self, mem_univ, true_and, and_true]
    exact ((pin_iff hi x y a).mp (mem_filter.mp hy).2).1
  · intro y hy
    dsimp only
    rw [update_idem]
    exact (congrArg (update y i) ((pin_iff hi x y i).mp (mem_filter.mp hy).2).2.symm).trans
      (update_eq_self i y)
  · intro y hy
    dsimp only
    rw [update_idem, ← ((pin_iff hi x y a).mp (mem_filter.mp hy).2).2]
    exact update_eq_self i y
  · intro y hy
    rw [law_ratio hR i a y ((pin_iff hi x y i).mp (mem_filter.mp hy).2).2]
    ring

theorem choice (hR : 1 ≤ R) (hi : i ∈ U) (x : V → V) (a : V) :
    prob v (law V R) U i x a =
    prob v (law V R) U i x i * (1 + (R-1) * incoming R U i x a) := by
  rw [prob_mass R hi, prob_mass R hi, mass_choice hR hi x a, div_mul_eq_mul_div]

theorem pair (R : ℝ) (hi : i ∈ U) (hk : k ∈ U.erase i) (x : V → V) (a z : V) :
    prob v (law V R) U i x a * prob v (law V R) (U.erase i) k (update x i a) z =
    prob v (law V R) U k x z * prob v (law V R) (U.erase k) i (update x k z) a := by
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  have hi' : i ∈ U.erase k := mem_erase.mpr ⟨hne.symm,hi⟩
  rw [prob_mass R hi, prob_mass R hk, prob_mass R hk', prob_mass R hi',
    erase_right_comm, update_comm hne.symm]
  have h₁ := (mass_pos R (U.erase i) (update x i a)).ne'
  have h₂ := (mass_pos R (U.erase k) (update x k z)).ne'
  have h₃ := (mass_pos R U x).ne'
  field_simp

theorem tilt_ratio (hR : 1 ≤ R) (hi : i ∈ U) (hk : k ∈ U.erase i) (x : V → V) (a z : V) :
    prob v (law V R) (U.erase i) k (update x i a) z * (1 + (R-1)*incoming R U i x a) =
    prob v (law V R) (U.erase i) k (update x i i) z *
      (1 + (R-1) * incoming R (U.erase k) i (update x k z) a) := by
  have hi' : i ∈ U.erase k := mem_erase.mpr ⟨(mem_erase.mp hk).1.symm,hi⟩
  apply mul_left_cancel₀ (prob_pos R hi x i).ne'
  rw [← mul_assoc, ← mul_assoc, pair R hi hk x i z]
  conv_lhs => rw [mul_right_comm, ← choice hR hi, pair R hi hk x a z]
  conv_rhs => rw [mul_assoc, ← choice hR hi']

theorem bonus_pos (hR : 1 ≤ R) (U : Finset V) (i : V) (x : V → V) (a : V) :
    0 < 1 + (R-1) * incoming R U i x a := by
  refine add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hR) ?_)
  unfold incoming
  split
  · exact le_rfl
  · next h =>
      split
      · next ha => exact (prob_pos R (mem_erase.mpr ⟨h, ha⟩) (update x i i) i).le
      · split <;> norm_num

theorem inactive (hR : 1 ≤ R) (hi : i ∈ U) (ha : a ∉ U)
    (hk : k ∈ U.erase i) (x : V → V) (z : V) :
    prob v (law V R) (U.erase i) k (update x i a) z =
    prob v (law V R) (U.erase i) k (update x i i) z := by
  have hne : a ≠ k := fun e => ha (e.symm ▸ (mem_erase.mp hk).2)
  apply mul_right_cancel₀ (bonus_pos hR U i x a).ne'
  rw [tilt_ratio hR hi hk]
  have hf : a ∉ U.erase k := fun hm => ha (mem_erase.mp hm).2
  simp [incoming, ha, hf, hne]

/-- A reciprocal choice at a site other than k pins a to an already pinned
vertex and so has the same effect on k as abstention at a. -/
theorem active_ratio (hR : 1 ≤ R) (ha : a ∈ U.erase i)
    (hk : k ∈ U.erase i) (x : V → V) (z : V) :
    prob v (law V R) (U.erase i) k (update x i i) z *
      incoming R (U.erase k) i (update x k z) a =
    incoming R U i x a *
      (if k = a then (if z = i then 1 else 0) else
       prob v (law V R) ((U.erase i).erase a) k (update (update x i i) a a) z) := by
  obtain ⟨hai,haU⟩ := mem_erase.mp ha
  by_cases e : k = a
  · subst k
    by_cases hz : z = i <;> simp [incoming, hai, haU, hz]
  have hk' : k ∈ (U.erase i).erase a := mem_erase.mpr ⟨e,hk⟩
  have ha' : a ∈ U.erase k := mem_erase.mpr ⟨Ne.symm e,haU⟩
  rw [if_neg e, incoming, if_neg hai, if_pos ha', incoming, if_neg hai, if_pos haU,
    erase_right_comm (a:=k) (b:=i), update_comm (mem_erase.mp hk).1]
  rw [← pair R ha hk' (update x i i) i z, inactive hR ha (notMem_erase i U) hk']

theorem tilt (hR : 1 ≤ R) (hi : i ∈ U) (ha : a ∈ U.erase i)
    (hk : k ∈ U.erase i) (x : V → V) (z : V) :
    prob v (law V R) (U.erase i) k (update x i a) z -
    prob v (law V R) (U.erase i) k (update x i i) z =
    (R-1) * incoming R U i x a / (1 + (R-1) * incoming R U i x a) *
      ((if k = a then (if z = i then 1 else 0) else
       prob v (law V R) ((U.erase i).erase a) k (update (update x i i) a a) z) -
       prob v (law V R) (U.erase i) k (update x i i) z) := by
  rw [div_mul_eq_mul_div, eq_div_iff (bonus_pos hR U i x a).ne', sub_mul, tilt_ratio hR hi hk]
  have he := active_ratio hR ha hk x z
  linear_combination (R - 1) * he

end Clique
