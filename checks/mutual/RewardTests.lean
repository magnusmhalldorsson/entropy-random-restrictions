import RewardRows
noncomputable section
namespace Clique.Range
open EntropyBridge Finset Block CliqueBounds.Bounds
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {S U : Finset V} {i j a b : V} {x : V → V} {R : ℝ} {ν : (V → V) → ℝ}
local notation "N" => (Fintype.card V : ℝ)
local notation "α" => (R/N)

def cells (S : Finset V) : Cells V V (V × V) where
  owner := Prod.fst
  letters d := {d.2}
  active U := (U ∩ S) ×ˢ (U ∩ S)
  free _ _ hd := (mem_inter.mp (mem_product.mp hd).1).1
  unique _ _ h _ hu hv := Prod.ext h ((mem_singleton.mp hu).symm.trans (mem_singleton.mp hv))

omit [Nonempty V] in
theorem column (S J : Finset V) (j b : V) (r : V × V → ℝ) :
    (∑ d, if tag (cells S) J j d ∧ b ∈ (cells S).letters d then r d else 0) =
      if j ∈ J ∩ S ∧ b ∈ J ∩ S then r (j,b) else 0 := by
  rw [sum_eq_single (j,b)]
  · simp [tag,cells]
  · intro d _ hne
    exact if_neg fun hd => hne (Prod.ext hd.1.2 (mem_singleton.mp hd.2).symm)
  · simp

def L (r : ℝ) (c d : V × V) := 4/N * f r univ c.1 c.2 d.1 d.2
def H (r : ℝ) (i : V) (d : V × V) :=
  2*((if d.2 = i then 2*(r/N) else 0) + 4*(r/N)/N * (2*(r/N)))

variable (h : Small V R) (hp : Global.Pin v (law V R) S ν)
include h
theorem L0 (c d : V × V) : 0 ≤ L R c d := mul_nonneg (by positivity) (f0 h _ _ _ _ _)
theorem H0 (i : V) (d : V × V) : 0 ≤ H R i d := by
  have hn := size V
  have hr := pos h
  unfold H; split <;> positivity

include hp
theorem active_col (hi : i ∈ U ∩ S) (ha : a ∈ U ∩ S)
    (o : Order U i) (hl : ∀ j ∈ U.erase i, a ∈ U → a ∈ o.J j)
    (hj : j ∈ U.erase i) (hx : 0 < ν x) (b : V) :
    changeAt v ν o (ctr R ν S o) a j x b ≤
      if j ∈ o.J j ∩ S ∧ b ∈ o.J j ∩ S then L R (i,a) (j,b) else 0 := by
  refine (diff_le h hp o hj hx (a:=a) (fun e => hl j hj (mem_inter.mp e).1) b).trans ?_
  simp only [show j ∈ o.J j ∩ S ↔ j ∈ S from ⟨fun e => (mem_inter.mp e).2,
    fun e => mem_inter.mpr ⟨o.present j hj,e⟩⟩]
  simp only [(mem_inter.mp hi).2, true_and]
  split
  · have he : f R (U ∩ S) i a j b = f R univ i a j b := by simp [f,g,ha]
    rw [he]
    exact mul_le_mul_of_nonneg_right (by
      rw [show (4:ℝ)/N = 2*(2/N) by ring]
      exact mul_le_mul_of_nonneg_left ((identities h.one).free_bound h.one (rn h) hi x ha) (by norm_num))
      (f0 h _ _ _ _ _)
  · exact le_rfl

theorem rest_col (hi : i ∈ U) (o : Order U i) (hj : j ∈ U.erase i) (hx : 0 < ν x) (b : V) :
    ∑ a ∈ rest (cells S) U i, changeAt v ν o (ctr R ν S o) a j x b ≤
      if j ∈ o.J j ∩ S ∧ b ∈ o.J j ∩ S then H R i (j,b) else 0 := by
  have hw (a : V) (ha : a ∈ rest (cells S) U i) (his : i ∈ S) : a ∉ U ∩ S :=
    fun e => (mem_filter.mp ha).2 ⟨(i,a),⟨mem_product.mpr ⟨mem_inter.mpr ⟨hi,his⟩,e⟩,rfl⟩,
      mem_singleton_self _⟩
  by_cases his : i ∈ S
  · refine (sum_le_sum fun a ha =>
      diff_le h hp o hj hx (a:=a) (fun e => False.elim (hw a ha his e)) b).trans ?_
    simp only [his,true_and]
    simp only [show j ∈ o.J j ∩ S ↔ j ∈ S from ⟨fun e => (mem_inter.mp e).2,
      fun e => mem_inter.mpr ⟨o.present j hj,e⟩⟩]
    by_cases he : j ∈ S ∧ b ∈ o.J j ∩ S
    · simp only [if_pos he]
      have hiw := mem_inter.mpr ⟨hi,his⟩
      calc
        _ = ∑ a ∈ rest (cells S) U i, P R (U ∩ S) i x a * H R i (j,b) := by
          refine sum_congr rfl fun a ha => ?_
          simp only [f,g,hw a ha his,false_and,if_false,zero_add,H]
          ring
        _ ≤ ∑ a, P R (U ∩ S) i x a * H R i (j,b) := sum_le_univ_sum_of_nonneg fun a =>
          mul_nonneg (prob_pos R hiw x a).le (H0 h _ _)
        _ = _ := by rw [← sum_mul,total_prob,one_mul]
    · simp only [if_neg he,sum_const_zero,le_refl]
  · have z (a : V) : changeAt v ν o (ctr R ν S o) a j x b ≤ 0 := by
      unfold changeAt diff ctr
      split
      · next hb =>
        have hh : ¬(i ∈ S ∧ j ∈ S) := fun e => his e.1
        rw [centre,if_neg hh,if_pinned (nn R) hp hx hh a b hb,prob,sub_self,abs_zero]
      · simp
    refine (sum_nonpos fun a _ => z a).trans ?_
    split; exact H0 h _ _; exact le_rfl

def test (h : Small V R) (hp : Global.Pin v (law V R) S ν) {s : ℝ} (hs : 0 < s) :
    Tests (cells S) v ν where
  L := L R
  H := H R
  w := 1/8
  s := s
  K := 2*R
  L0 := L0 h
  H0 := H0 h
  w0 := by norm_num
  s0 := hs
  K1 := by linarith [h.one]
  amp := by
    intro U i hi x hx a
    by_cases his : i ∈ S
    · rw [prob_inter (nn R) hp hx,prob_inter (nn R) hp hx,
        inter_eq_left.mpr (singleton_subset_iff.mpr his)]
      exact amp h (mem_inter.mpr ⟨hi,his⟩) x a
    · rw [frozen (nn R) hp hx his,frozen (nn R) hp hx his]
      split <;> linarith [h.one]
  cell := by
    intro U d hd
    obtain ⟨i,a⟩ := d
    have hi := (mem_product.mp hd).1
    have ha := (mem_product.mp hd).2
    have hu : i ∈ U := (mem_inter.mp hi).1
    let o := (ordered hu a).choose
    have hl := (ordered hu a).choose_spec
    change Group _ _ _ U i {a} _ _
    refine ⟨o,ctr R ν S o,?_,?_⟩
    · intro b hb
      rw [mem_singleton.mp hb]
      exact row h hp hu o a (fun j hj e => hl j hj (mem_inter.mp e).1)
    · intro j hj x hx b
      rw [sum_singleton,column]
      exact active_col h hp hi ha o hl hj hx b
  residualGroup := by
    intro U i hi
    let o := Order.ofList hi (U.erase i).toList (nodup_toList _) (toList_toFinset _)
    refine ⟨o,ctr R ν S o,?_,?_⟩
    · intro a ha
      by_cases his : i ∈ S
      · refine row h hp hi o a (fun j hj e => False.elim ?_)
        exact (mem_filter.mp ha).2 ⟨(i,a),⟨mem_product.mpr ⟨mem_inter.mpr ⟨hi,his⟩,e⟩,rfl⟩,
          mem_singleton_self _⟩
      · intro x hx
        have hh (j : V) (b : V) : changeAt v ν o (ctr R ν S o) a j x b = 0 := by
          unfold changeAt diff ctr
          split
          · next hb =>
            have hn : ¬(i ∈ S ∧ j ∈ S) := fun e => his e.1
            rw [centre,if_neg hn,if_pinned (nn R) hp hx hn a b hb,prob,sub_self,abs_zero]
          · simp
        simp only [hh,zero_mul,sum_const_zero,frozen (nn R) hp hx his]
        split <;> norm_num
    · intro j hj x hx b
      rw [column]
      exact rest_col h hp hi o hj hx b
end Clique.Range
