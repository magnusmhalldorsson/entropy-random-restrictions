import SweepStep
/-! # Sum over all block updates and one idle step
The expected change in a column depends on whether the site is covered.
Covered sites have small total incoming influence. Uncovered sites have
score at least one, so the second coefficient pays for their full column. -/
noncomputable section
open Finset EntropyBridge
namespace Sweep
variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
  {U : Finset V} {ε L a b C : ℝ} {m : ℕ} {z : V → ℝ} {B : Finset (Finset V)}
variable {Ω X : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    {v : V → Ω → X} {μ ρ : Ω → ℝ}

omit [Fintype X] in
lemma column (r : Rules v μ J m L C) (t : Blocks J U m ε z B)
    (i : V) (_hi : i ∈ U) (F : Finset V)
    (hF : ∀ G ∈ B, i ∉ G → G ⊆ U \ F) :
    ∑ G ∈ B, (if i ∈ G then 0 else edge J G i) ≤ ∑ j ∈ U \ F, J j i := by
  let D := B.filter fun G => i ∉ G
  have hd : (D : Set (Finset V)).PairwiseDisjoint id := by
    intro G hG H hH hn
    exact disjoint_left.mpr fun k hk hl =>
      hn (t.unique _ (mem_filter.mp hG).1 _ (mem_filter.mp hH).1 k hk hl)
  have he : (∑ G ∈ B, if i ∈ G then 0 else edge J G i) = ∑ G ∈ D, edge J G i := by
    simp [D,sum_filter,ite_not]
  rw [he,show (∑ G ∈ D, edge J G i) = ∑ j ∈ D.biUnion id, J j i from
    (sum_biUnion hd).symm]
  exact sum_le_sum_of_subset_of_nonneg (fun j hj => by
    obtain ⟨G,hG,hj⟩ := mem_biUnion.mp hj
    exact hF G (mem_filter.mp hG).1 (mem_filter.mp hG).2 hj)
    fun j _ _ => r.nn j i

def rate (L : ℝ) := 1 + 64*L

omit [Fintype X] in
lemma coeff (r : Rules v μ J m L C) (t : Blocks J U m ε z B)
    (he : 0 ≤ ε) (hc : 128*C*ε ≤ 1) (ha : 4*C ≤ a) (hb : a ≤ b)
    (i : V) (hi : i ∈ U) :
    -a/4 + b * rate L * z i +
      (∑ F ∈ B, if i ∈ F then (1/2) * price a b z i else 0) ≥
      ∑ F ∈ B, if i ∈ F then 0 else 32 * edge J F i * price a b z i := by
  let w := price a b z i
  have a0 : 0 ≤ a := by linarith [r.one]
  have b0 := a0.trans hb
  have p := t.pos i
  have hwa : w = a + b*z i := rfl
  have hw : a ≤ w := by rw [hwa]; exact le_add_of_nonneg_right (mul_nonneg b0 p)
  have h0 := a0.trans hw
  have eq : (∑ F ∈ B, if i ∈ F then 0 else 32 * edge J F i * price a b z i) =
      (32 * w) * ∑ F ∈ B, if i ∈ F then 0 else edge J F i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro F _
    split <;> unfold w <;> ring
  rw [eq]
  have hn : ∀ F ∈ B, 0 ≤ if i ∈ F then (1/2) * price a b z i else (0 : ℝ) := by
    intro F _
    split
    · exact mul_nonneg (by norm_num) h0
    · exact le_rfl
  have hr : 0 ≤ b * rate L * z i :=
    mul_nonneg (mul_nonneg b0 (by unfold rate; linarith [r.lpos])) p
  by_cases hx : ∃ F ∈ B, i ∈ F
  · obtain ⟨F,hF,hif⟩ := hx
    have h1 := column r t i hi F (by
      intro G hG hng j hj
      exact mem_sdiff.mpr ⟨t.inside _ hG hj,fun h => hng (t.unique _ hF _ hG j h hj ▸ hif)⟩)
    have h2 : (∑ j ∈ U \ F, J j i) ≤ ε := by
      refine (sum_le_sum ?_).trans (t.cut F hF i hif)
      intro j _
      rw [r.sym]
      exact single_le_sum (fun k _ => r.nn k j) hif
    have h3 := single_le_sum hn hF
    rw [if_pos hif] at h3
    have h4 : ε ≤ 1/128 := by nlinarith [r.one]
    refine (mul_le_mul_of_nonneg_left ((h1.trans h2).trans h4) (by positivity : 0 ≤ 32*w)).trans ?_
    change (1/2) * w ≤ _ at h3
    linarith only [h3,hw,hr]
  · have hz : 1 ≤ z i := le_of_not_gt (fun h => hx (t.covered i hi h))
    have h1 := column r t i hi ∅ (fun G hG _ => by simpa using t.inside G hG)
    have h2 : (∑ j ∈ U \ ∅, J j i) ≤ L := by
      simp_rw [r.sym _ i]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => r.nn i j).trans (r.row i)
    refine (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : 0 ≤ 32*w)).trans ?_
    have hw' : a ≤ b*z i := hb.trans (le_mul_of_one_le_right b0 hz)
    unfold rate
    linarith only [sum_nonneg hn,hw',a0,
      mul_le_mul_of_nonneg_right (show w ≤ 2*(b*z i) by linarith) r.lpos]

def count (B : Finset (Finset V)) : ℝ := B.card + 1

lemma advance (r : Rules v μ J m L C) (t : Blocks J U m ε z B)
    (he : 0 ≤ ε) (hc : 128*C*ε ≤ 1) (ha : 4*C ≤ a) (hb : a ≤ b)
    (bd : Bound v μ U (price a b z)) {a' b' : ℝ}
    (h1 : count B * a - a/4 ≤ count B * a')
    (h2 : count B * b + b * rate L ≤ count B * b') :
    Bound v μ U (price a' b' z) := by
  intro ρ h
  let e := fun i => residual v ρ μ {i}
  let D := residual v ρ μ U
  let Y := ∑ i ∈ U, price a b z i * e i
  let g := fun F : Finset V => fun i => if i ∈ F then (1/2)*price a b z i else 0
  let f := fun F : Finset V => fun i => if i ∈ F then 0 else 32 * edge J F i * price a b z i
  have aux (F : Finset V) (hf : F ∈ B) :
      D + ∑ i ∈ U, g F i * e i ≤ Y + ∑ i ∈ U, f F i * e i := by
    have hU : U.filter (fun i => i ∈ F) = F := by
      ext i; simp only [mem_filter,and_iff_right_of_imp (show i ∈ F → i ∈ U from @t.inside F hf i)]
    have hU' : U.filter (fun i => i ∉ F) = U \ F := by ext; simp
    have ho := one_step r t he hc ha hb bd hf h
    rw [mul_sum] at ho
    have flip (p : Prop) [Decidable p] (x : ℝ) : (if p then 0 else x) = (if ¬p then x else 0) := by simp
    simp only [g,f,ite_mul, zero_mul,flip,← sum_filter,hU,hU']
    simpa only [D,Y,e,mul_assoc] using ho
  have hh := sum_le_sum aux
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    sum_comm (s := B) (t := U),sum_comm (s := B) (t := U)] at hh
  have hc' : 0 < count B := by unfold count; positivity
  apply le_of_mul_le_mul_left _ hc'
  have hcst : count B * D + ∑ i ∈ U, (∑ F ∈ B, g F i) * e i ≤
      count B * Y + ∑ i ∈ U, (∑ F ∈ B, f F i) * e i := by
    simp only [sum_mul,count,add_mul,one_mul]
    linarith only [hh,show D ≤ Y from bd ρ h]
  apply le_of_add_le_add_right (a := ∑ i ∈ U, (∑ F ∈ B, g F i) * e i)
  refine hcst.trans ?_
  unfold Y
  rw [mul_sum,mul_sum (s := U) (a := count B),← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc,← add_mul,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Global.residual_nonneg h _ _)
  have hh' : -a/4 + b * rate L * z i + (∑ F ∈ B, g F i) ≥ ∑ F ∈ B, f F i :=
    coeff r t he hc ha hb i hi
  unfold price
  linarith only [h1,mul_le_mul_of_nonneg_right h2 (t.pos i),hh']
end Sweep
