import TreeBase
/-! # Selecting disjoint blocks by minimum scores
For each i choose a minimum-score superset D i of the singleton. Partition
the low-score sites by membership in all the chosen low-score sets. Each
block lies inside every member’s chosen set. A separating set certifies
that every edge leaving the block is weak. The bounds are simultaneous
for the ordinary boundary and the boundary weighted by the minima. -/
noncomputable section
open Finset EntropyBridge
namespace Sweep
variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
  {U : Finset V} {d q L : ℝ} {m : ℕ}

omit [Fintype V] [DecidableEq V] in
lemma edge_nn (h0 : ∀ i j, 0 ≤ J i j) (F : Finset V) (j : V) :
    0 ≤ edge J F j := sum_nonneg fun i _ => h0 i j

omit [Fintype V] in
lemma tree_pos (h0 : ∀ i j, 0 ≤ J i j) (hd : 0 < d) (hq : 0 < q)
    (U : Finset V) (n : ℕ) (F : Finset V) : 0 < tree J d q U n F := by
  induction n generalizing F with
  | zero => simp [tree]
  | succ n ih =>
    rw [tree]
    exact add_pos_of_pos_of_nonneg hq (mul_nonneg hd.le
      (sum_nonneg fun j _ => mul_nonneg (edge_nn h0 F j) (ih _).le))

structure Blocks (J : V → V → ℝ) (U : Finset V) (m : ℕ) (ε : ℝ)
    (z : V → ℝ) (B : Finset (Finset V)) : Prop where
  pos : ∀ i, 0 ≤ z i
  inside : ∀ F ∈ B, F ⊆ U
  size : ∀ F ∈ B, 0 < F.card ∧ F.card ≤ m
  unique : ∀ F ∈ B, ∀ G ∈ B, ∀ i ∈ F, i ∈ G → F = G
  covered : ∀ i ∈ U, z i < 1 → ∃ F ∈ B, i ∈ F
  cut : ∀ F ∈ B, ∀ i ∈ F, ∑ j ∈ U \ F, edge J F j ≤ ε
  weighted : ∀ F ∈ B, ∀ i ∈ F, ∑ j ∈ U \ F, edge J F j * z j ≤ ε * z i

lemma select_blocks (h0 : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J i j = J j i)
    (hd : 0 < d) (hq : 0 < q) (U : Finset V) (m : ℕ) :
    ∃ z B, Blocks J U m ((1+(m:ℝ)^2)/d) z B ∧
      ∀ i, z i ≤ tree J d q U m {i} := by
  let s := score J d q U m
  have sp (F : Finset V) : 0 < s F := tree_pos h0 hd hq _ _ _
  have hmin (i : V) : ∃ F : Finset V, i ∈ F ∧
      (∀ G, i ∈ G → (i ∈ U → G ⊆ U) → s F ≤ s G) ∧ (i ∈ U → F ⊆ U) := by
    -- Minimise over all sets inside U when i is retained.
    let R := univ.filter fun F : Finset V => i ∈ F ∧ (i ∈ U → F ⊆ U)
    have hi : ({i} : Finset V) ∈ R := by simp [R]
    obtain ⟨F,hF,hm⟩ := exists_min_image R s ⟨_,hi⟩
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hF
    exact ⟨F,h1,fun G hg hgu => hm _ (mem_filter.mpr ⟨mem_univ _,hg,hgu⟩),h2⟩
  choose D hd1 hd2 hd3 using hmin
  let z := fun i => s (D i)
  have zp (i) : 0 < z i := sp _
  have zmin (i) (F : Finset V) (hi : i ∈ F) (hf : F ⊆ U) : z i ≤ s F :=
    hd2 i F hi fun _ => hf
  have sz (i) (h : z i < 1) : (D i).card ≤ m := by
    by_contra! hn
    have he : m+1-(D i).card = 0 := by omega
    simp [z,s,score,he,tree] at h
  have factor (i) (hi : i ∈ U) (h : z i < 1) :
      (∑ j ∈ U \ D i, edge J (D i) j * s (insert j (D i))) ≤ z i / d := by
    rw [le_div_iff₀ hd, mul_comm]
    have hc : m+1-(D i).card = (m-(D i).card)+1 := by have := sz i h; omega
    have eq : z i = q + d * ∑ j ∈ U \ D i, edge J (D i) j * s (insert j (D i)) := by
      unfold z s score
      rw [hc,tree]
      congr 2
      apply sum_congr rfl
      intro j hj
      rw [card_insert_of_notMem (mem_sdiff.mp hj).2,Nat.add_sub_add_right]
    linarith
  have cuts (i) (hi : i ∈ U) (h : z i < 1) :
      ∑ j ∈ U \ D i, edge J (D i) j ≤ 1/d := by
    apply le_of_mul_le_mul_right _ (zp i)
    rw [sum_mul,one_div,inv_mul_eq_div]
    refine le_trans (sum_le_sum fun j hj => ?_) (factor i hi h)
    exact mul_le_mul_of_nonneg_left (zmin i _ (mem_insert_of_mem (hd1 i))
      (insert_subset (mem_sdiff.mp hj).1 (hd3 i hi))) (edge_nn h0 _ _)
  let P := U.filter fun i => z i < 1
  let C := fun i => U.filter fun j => ∀ k ∈ P, i ∈ D k ↔ j ∈ D k
  have self (i) (hi : i ∈ U) : i ∈ C i := mem_filter.mpr ⟨hi,fun _ _ => Iff.rfl⟩
  have same (i j) (h : j ∈ C i) : C i = C j := by
    ext k
    simp only [C, mem_filter]
    exact and_congr_right fun _ => ⟨fun e l hl => ((mem_filter.mp h).2 l hl).symm.trans (e l hl),
      fun e l hl => ((mem_filter.mp h).2 l hl).trans (e l hl)⟩
  have sub (i) (hi : i ∈ P) : C i ⊆ D i := fun _ hj =>
    ((mem_filter.mp hj).2 i hi).mp (hd1 i)
  have weak (i) (hi : i ∈ U) (j) (hj : j ∈ U) (hn : j ∉ C i) : J i j ≤ 1/d := by
    have aux (k) (hk : k ∈ P) (a b) (hb : b ∈ U) (ha : a ∈ D k) (hn : b ∉ D k) :
        J a b ≤ 1/d := by
      obtain ⟨hu,hz⟩ := mem_filter.mp hk
      exact (single_le_sum (f := fun x => J x b) (fun x _ => h0 x b) ha).trans
        ((single_le_sum (f := edge J (D k)) (fun x _ => edge_nn h0 _ _)
          (mem_sdiff.mpr ⟨hb,hn⟩)).trans (cuts k hu hz))
    by_contra! h
    apply hn
    refine mem_filter.mpr ⟨hj,fun k hk => ⟨fun a => Classical.byContradiction fun b => ?_,
      fun a => Classical.byContradiction fun b => ?_⟩⟩
    · exact h.not_ge (aux k hk i j hj a b)
    · exact h.not_ge ((hs i j).le.trans (aux k hk j i hi a b))
  have charge (i) (hi : i ∈ P) (w : V → ℝ) (w0 : ∀ j, 0 ≤ w j)
      (ww : ∀ j ∈ D i, w j ≤ w i)
      (ww' : ∑ j ∈ U \ D i, edge J (D i) j * w j ≤ w i / d) :
      ∑ j ∈ U \ C i, edge J (C i) j * w j ≤ (1+(m:ℝ)^2)/d * w i := by
    obtain ⟨hu,hz⟩ := mem_filter.mp hi
    have hD := hd3 i hu
    have hc := sub i hi
    have hsplit : U \ C i = (U \ D i) ∪ (D i \ C i) := by
      ext j
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => or_iff_not_imp_left.mpr fun hn =>
        ⟨Classical.byContradiction fun h' => hn ⟨h.1,h'⟩,h.2⟩,
        fun h => h.elim (fun h => ⟨h.1,mt (@hc j) h.2⟩) (fun h => ⟨hD h.1,h.2⟩)⟩
    rw [hsplit,sum_union (disjoint_left.mpr fun _ h k =>
      (mem_sdiff.mp h).2 (mem_sdiff.mp k).1)]
    have sz' : ((D i).card : ℝ) ≤ m := by exact_mod_cast sz i hz
    have sc : ((C i).card : ℝ) ≤ m := (Nat.cast_le.mpr (card_le_card hc)).trans sz'
    have sd : (((D i \ C i).card) : ℝ) ≤ m :=
      (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans sz'
    have wi := w0 i
    refine le_trans (add_le_add (le_trans (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hc
        fun k _ _ => h0 k j) (w0 j)) ww') ?_)
      (show w i/d + (m:ℝ)*((m:ℝ)*(1/d)*w i) ≤ (1+(m:ℝ)^2)/d*w i by apply le_of_eq; ring)
    refine le_trans (sum_le_sum (g := fun _ => (m:ℝ)*(1/d)*w i) ?_) ?_
    · intro j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      refine mul_le_mul_of_nonneg_right ?_ (w0 j) |>.trans
        (mul_le_mul_of_nonneg_left (ww j hj) (by positivity : 0 ≤ (m:ℝ)*(1/d)))
      unfold edge
      refine (sum_le_sum fun k hk => weak k (hD (hc hk)) j (hD hj)
        (by rwa [← same _ _ hk])).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right sc (by positivity)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right sd (by positivity)
  refine ⟨z,P.image C,⟨fun i => (zp i).le,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro F hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    exact filter_subset _ _
  · intro F hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    exact ⟨card_pos.mpr ⟨_,self i (mem_filter.mp hi).1⟩,
      (card_le_card (sub i hi)).trans (sz _ (mem_filter.mp hi).2)⟩
  · intro F hf G hg i hi hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hf
    obtain ⟨l,_,rfl⟩ := mem_image.mp hg
    exact (same k i hi).trans (same l i hj).symm
  · exact fun i hi hz => ⟨C i,mem_image_of_mem _ (mem_filter.mpr ⟨hi,hz⟩),self i hi⟩
  · intro F hf i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hf
    simpa using charge k hk (fun _ => 1) (fun _ => zero_le_one) (fun _ _ => le_rfl)
      (by simpa using cuts k (mem_filter.mp hk).1 (mem_filter.mp hk).2)
  · intro F hf i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hf
    have hu := (mem_filter.mp hi).1
    have hz := (zmin i _ (sub k hk hi) (hd3 _ (mem_filter.mp hk).1)).trans_lt
      (show s (D k) < 1 from (mem_filter.mp hk).2)
    rw [same k i hi]
    apply charge i (mem_filter.mpr ⟨hu,hz⟩) z (fun j => (zp j).le)
      (fun j hj => zmin j _ hj (hd3 _ hu))
    refine le_trans (sum_le_sum fun j hj => ?_) (factor i hu hz)
    exact mul_le_mul_of_nonneg_left (zmin j _ (mem_insert_self _ _)
      (insert_subset (mem_sdiff.mp hj).1 (hd3 _ hu))) (edge_nn h0 _ _)
  · intro i
    have h := hd2 i {i} (mem_singleton_self i) (by simp)
    simpa [score,s,z] using h
end Sweep
