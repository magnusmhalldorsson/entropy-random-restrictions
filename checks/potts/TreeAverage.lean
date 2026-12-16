import TreeBase

noncomputable section
open Finset EntropyBridge
namespace Sweep
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem keep_subset_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (l : List V) :
    l.Nodup → ∀ I : Finset V,
      keep l p (fun U => if I ⊆ U then (1:ℝ) else 0) ≤ p ^ I.card := by
  induction l with
  | nil =>
    intro _ I
    simp only [keep]
    split_ifs with h
    · rw [Finset.subset_empty.mp h]; simp
    · exact pow_nonneg hp _
  | cons i l ih =>
    intro hl I
    rw [List.nodup_cons] at hl
    simp only [keep, Finset.subset_insert_iff]
    by_cases hi : i ∈ I
    · have hA := ih hl.2 (I.erase i)
      have hC : keep l p (fun U => if I ⊆ U then (1:ℝ) else 0) ≤ 0 := by
        calc keep l p (fun U => if I ⊆ U then (1:ℝ) else 0)
              ≤ keep l p (fun _ => (0:ℝ)) := by
              apply keep_mono l hp hp'
              intro U hU
              have : ¬ I ⊆ U := fun h => hl.1 (List.mem_toFinset.mp (hU (h hi)))
              simp [this]
          _ = 0 := Independent.keep_const l p 0
      have h1 : 0 ≤ 1 - p := by linarith
      calc _ ≤ p * p ^ (I.erase i).card + (1 - p) * 0 :=
            add_le_add (mul_le_mul_of_nonneg_left hA hp) (mul_le_mul_of_nonneg_left hC h1)
        _ = p ^ I.card := by rw [← Finset.card_erase_add_one hi]; ring
    · have he : I.erase i = I := by
        ext x
        rw [Finset.mem_erase]
        exact ⟨fun h => h.2, fun hx => ⟨fun h => hi (by rw [← h]; exact hx), hx⟩⟩
      rw [he]
      nlinarith [ih hl.2 I]

theorem tree_bound (J : V → V → ℝ) {d q L p : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hL : 0 ≤ L) (h0 : ∀ i j, 0 ≤ J i j) (row : ∀ i, ∑ j, J i j ≤ L)
    (hp : 0 < p) (hp' : p ≤ 1) (m : ℕ) (S : Finset V) (n : ℕ) :
    ∀ I F : Finset V, I ⊆ F → F.card + n ≤ m + 1 →
      ∑ U, Independent.weight S p U * (if I ⊆ U then tree J d q U n F else 0) ≤
        p ^ I.card * ((1 + d * ((m:ℝ) + 1) * L) ^ n * (q + p ^ n)) := by
  have hP : ∀ I : Finset V,
      ∑ U, Independent.weight S p U * (if I ⊆ U then (1:ℝ) else 0) ≤ p ^ I.card := by
    intro I
    have h := keep_subset_le hp.le hp' S.toList S.nodup_toList I
    rwa [← Independent.expectation] at h
  induction n with
  | zero =>
    intro I F _ _
    simp only [tree, pow_zero, one_mul]
    exact (hP I).trans (le_mul_of_one_le_right (pow_nonneg hp.le _) (by linarith))
  | succ n ih =>
    intro I F hIF hcard
    have hpt : ∀ U, Independent.weight S p U * (if I ⊆ U then tree J d q U (n + 1) F else 0) =
        q * (Independent.weight S p U * (if I ⊆ U then (1:ℝ) else 0)) +
        d * (∑ j ∈ univ \ F, edge J F j * (Independent.weight S p U *
          (if insert j I ⊆ U then tree J d q U n (insert j F) else 0))) := by
      intro U
      by_cases hU : I ⊆ U
      · have hs : ∑ j ∈ univ \ F, edge J F j * (Independent.weight S p U *
            (if insert j I ⊆ U then tree J d q U n (insert j F) else 0)) =
            Independent.weight S p U *
              (∑ j ∈ U \ F, edge J F j * tree J d q U n (insert j F)) := by
          have hf : U \ F = (univ \ F).filter (fun j => j ∈ U) := by
            ext j
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          rw [hf, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : j ∈ U
          · rw [if_pos (Finset.insert_subset_iff.mpr ⟨hj, hU⟩), if_pos hj]; ring
          · rw [if_neg (fun h => hj (h (Finset.mem_insert_self j I))), if_neg hj]; ring
        rw [hs, if_pos hU, if_pos hU]
        simp only [tree]
        ring
      · have hs : ∑ j ∈ univ \ F, edge J F j * (Independent.weight S p U *
            (if insert j I ⊆ U then tree J d q U n (insert j F) else 0)) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          rw [if_neg (fun h => hU (fun x hx => h (Finset.mem_insert_of_mem hx)))]; ring
        rw [hs, if_neg hU, if_neg hU]; ring
    have hsum : ∑ U, Independent.weight S p U * (if I ⊆ U then tree J d q U (n + 1) F else 0) =
        q * (∑ U, Independent.weight S p U * (if I ⊆ U then (1:ℝ) else 0)) +
        d * (∑ j ∈ univ \ F, edge J F j * (∑ U, Independent.weight S p U *
          (if insert j I ⊆ U then tree J d q U n (insert j F) else 0))) := by
      rw [Finset.sum_congr rfl (fun U _ => hpt U)]
      simp only [Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    rw [hsum]
    have he0 : ∀ j, 0 ≤ edge J F j := fun j => by
      unfold edge; exact Finset.sum_nonneg (fun i _ => h0 i j)
    have hIH : ∀ j ∈ univ \ F, ∑ U, Independent.weight S p U *
        (if insert j I ⊆ U then tree J d q U n (insert j F) else 0) ≤
        p ^ (I.card + 1) * ((1 + d * ((m:ℝ) + 1) * L) ^ n * (q + p ^ n)) := by
      intro j hj
      have hjF : j ∉ F := by simpa using hj
      have hjI : j ∉ I := fun h => hjF (hIF h)
      have h := ih (insert j I) (insert j F) (Finset.insert_subset_insert j hIF)
        (by rw [Finset.card_insert_eq_ite, if_neg hjF]; omega)
      rwa [Finset.card_insert_eq_ite, if_neg hjI] at h
    have hF : (F.card : ℝ) ≤ (m:ℝ) + 1 := by
      have : F.card ≤ m + 1 := by omega
      exact_mod_cast this
    have hE : ∑ j ∈ univ \ F, edge J F j ≤ ((m:ℝ) + 1) * L := by
      calc ∑ j ∈ univ \ F, edge J F j ≤ ∑ j, edge J F j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => he0 j)
        _ = ∑ i ∈ F, ∑ j, J i j := by unfold edge; exact Finset.sum_comm
        _ ≤ ∑ _i ∈ F, L := Finset.sum_le_sum (fun i _ => row i)
        _ = (F.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m:ℝ) + 1) * L := mul_le_mul_of_nonneg_right hF hL
    have hB0 : 0 ≤ d * ((m:ℝ) + 1) * L := mul_nonneg (mul_nonneg hd (by positivity)) hL
    have hA1 : 1 ≤ (1 + d * ((m:ℝ) + 1) * L) ^ n := one_le_pow₀ (by linarith)
    have hpn : 0 ≤ p ^ n := pow_nonneg hp.le n
    have hc : 0 ≤ p ^ I.card := pow_nonneg hp.le _
    have hK : 0 ≤ p ^ (I.card + 1) * ((1 + d * ((m:ℝ) + 1) * L) ^ n * (q + p ^ n)) :=
      mul_nonneg (pow_nonneg hp.le _) (mul_nonneg (by linarith) (by linarith))
    have hS : ∑ j ∈ univ \ F, edge J F j * (∑ U, Independent.weight S p U *
          (if insert j I ⊆ U then tree J d q U n (insert j F) else 0)) ≤
        ((m:ℝ) + 1) * L * (p ^ (I.card + 1) * ((1 + d * ((m:ℝ) + 1) * L) ^ n * (q + p ^ n))) := by
      calc _ ≤ ∑ j ∈ univ \ F, edge J F j *
              (p ^ (I.card + 1) * ((1 + d * ((m:ℝ) + 1) * L) ^ n * (q + p ^ n))) :=
            Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hIH j hj) (he0 j))
        _ = (∑ j ∈ univ \ F, edge J F j) *
              (p ^ (I.card + 1) * ((1 + d * ((m:ℝ) + 1) * L) ^ n * (q + p ^ n))) := by
            rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hE hK
    have t1 : 0 ≤ p ^ I.card * (q * ((1 + d * ((m:ℝ) + 1) * L) ^ n - 1)) :=
      mul_nonneg hc (mul_nonneg hq (by linarith))
    have t2 : 0 ≤ p ^ I.card * ((d * ((m:ℝ) + 1) * L * (1 + d * ((m:ℝ) + 1) * L) ^ n) *
        (q * (1 - p))) :=
      mul_nonneg hc (mul_nonneg (mul_nonneg hB0 (by linarith)) (mul_nonneg hq (by linarith)))
    have t3 : 0 ≤ p ^ I.card * ((1 + d * ((m:ℝ) + 1) * L) ^ n * (p ^ n * p)) :=
      mul_nonneg hc (mul_nonneg (by linarith) (mul_nonneg hpn hp.le))
    calc _ ≤ q * p ^ I.card + d * (((m:ℝ) + 1) * L *
            (p ^ (I.card + 1) * ((1 + d * ((m:ℝ) + 1) * L) ^ n * (q + p ^ n)))) :=
          add_le_add (mul_le_mul_of_nonneg_left (hP I) hq) (mul_le_mul_of_nonneg_left hS hd)
      _ ≤ _ := by
        rw [pow_succ p I.card, pow_succ p n, pow_succ (1 + d * ((m:ℝ) + 1) * L) n]
        nlinarith [t1, t2, t3]

theorem tree_average (J : V → V → ℝ) {d q L p : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hL : 0 ≤ L) (h0 : ∀ i j, 0 ≤ J i j) (row : ∀ i, ∑ j, J i j ≤ L)
    (hp : 0 < p) (hp' : p ≤ 1) (m : ℕ) (S : Finset V) (i : V) :
    ∑ U, Independent.weight S p U * tree J d q U m {i} ≤
      (1+d*((m:ℝ)+1)*L)^m * (q + p^m) := by
  have h := tree_bound J hd hq hL h0 row hp hp' m S m ∅ {i} (Finset.empty_subset _)
    (by rw [Finset.card_singleton]; omega)
  simpa using h

end Sweep
