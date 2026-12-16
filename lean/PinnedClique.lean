import CliqueBounds

/-!
# Transfer the clique estimates to every feasible pinning

Keep the full alphabet and the original coordinates, including the frozen ones.
The effective free set is intersected with S at each mergePins. A reveal of a fixed
site conveys no information and a fixed output has zero change in every column.
-/
noncomputable section
namespace CliqueBounds.Bounds
open EntropyBridge Finset Block

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
  {v : V → Ω → V} {π ν : Ω → ℝ} {S U J : Finset V} {i j : V} {x : Ω} {R n : ℝ}
  {c : V → V → Finset V → V → (V → Option V) → ℝ}
  (bds : Bounds v π n R c) (hπ : ∀ x, 0 ≤ π x) (hp : Global.Pin v π S ν)

include hp in
theorem intersect_eq (hx : 0 < ν x) {y : Ω} (hy : 0 < ν y)
    (he : outside v U y = outside v U x) :
    outside v (U ∩ S) y = outside v (U ∩ S) x := by
  apply (agree _ _ _ _).mpr
  intro i hi
  by_cases h : i ∈ U
  · exact (agree _ _ _ _).mp (Global.pin_fixed hp y x hy hx) i
      (fun h' => hi (mem_inter.mpr ⟨h,h'⟩))
  · exact (agree _ _ _ _).mp he i h

include hp hπ
theorem pin_support (hx : 0 < ν x) : 0 < π x := by
  obtain ⟨y,_,rfl⟩ := hp
  exact (given_positive _ hπ hx).2

theorem prob_inter (hx : 0 < ν x) (U : Finset V) (i a : V) :
    prob v ν U i x a = prob v π (U ∩ S) i x a := by
  have h := Global.pin_nonneg hπ hp
  have hs (y : Ω) (hy : 0 < ν y) :
      outside v U y = outside v U x ↔ outside v (U ∩ S) y = outside v (U ∩ S) x :=
    ⟨intersect_eq hp hx hy, refine_obs v inter_subset_left y x⟩
  have hm : marginal (outside v U) ν (outside v U x) =
      marginal (outside v (U ∩ S)) ν (outside v (U ∩ S) x) := by
    simp only [marginal, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    rcases (h y).eq_or_lt with hy | hy
    · simp [← hy]
    · simp only [hs y hy]
  have he : given (outside v U) ν (outside v U x) =
      given (outside v (U ∩ S)) ν (outside v (U ∩ S) x) := by
    funext y
    unfold given
    rw [hm]
    rcases (h y).eq_or_lt with hy | hy
    · simp [← hy]
    · simp only [hs y hy]
  unfold prob
  rw [he]
  obtain ⟨z,_,rfl⟩ := hp
  rw [nested _ _ (refine_obs v inter_subset_right) hπ hx]

theorem frozen (hx : 0 < ν x) (hi : i ∉ S) (U : Finset V) (a : V) :
    prob v ν U i x a = if v i x = a then 1 else 0 := by
  have h := Global.pin_nonneg hπ hp
  have hm : 0 < marginal (outside v U) ν (outside v U x) := hx.trans_le (below _ h x)
  rw [prob, marginal_given, marginal, sum_filter]
  have he : (∑ y, if (outside v U y, v i y) = (outside v U x,a) then ν y else 0) =
      (if v i x = a then marginal (outside v U) ν (outside v U x) else 0) := by
    simp only [marginal, sum_filter, ite_sum_zero]
    refine sum_congr rfl fun y _ => ?_
    rcases (h y).eq_or_lt with hy | hy
    · simp [← hy]
    · have e := (agree _ _ _ _).mp (Global.pin_fixed hp y x hy hx) i hi
      simp only [Prod.mk.injEq, e]
      split_ifs <;> simp_all
  rw [he]
  split <;> simp [hm.ne']

theorem witness (hx : 0 < ν x) {b : V} (hb : 0 < prob v ν J j x b) :
    ∃ y, 0 < ν y ∧ outside v J y = outside v J x ∧ v j y = b := by
  have h := Global.pin_nonneg hπ hp
  rw [prob, marginal_given] at hb
  have hm := hx.trans_le (below (outside v J) h x)
  have hn := (div_pos_iff_of_pos_right hm).mp hb
  obtain ⟨y,hy,hne⟩ := exists_ne_zero_of_sum_ne_zero hn.ne'
  exact ⟨y,(h y).lt_of_ne (Ne.symm hne), Prod.mk.inj (mem_filter.mp hy).2⟩


omit hπ hp in
def mergePins (v : V → Ω → V) (ν : Ω → ℝ) (S : Finset V) (z : V → Option V) : V → Option V :=
  fun i => if i ∈ S then z i else
    if e : ∃ y, 0 < ν y then some (v i e.choose) else none

omit hπ hp in
theorem prefix_obs (hp : Global.Pin v π S ν) (hx : 0 < ν x) (J : Finset V) :
    mergePins v ν S (outside v J x) = outside v (J ∩ S) x := by
  funext k
  by_cases h : k ∈ S
  · simp [mergePins,h,outside]
  · have e : ∃ y, 0 < ν y := ⟨x,hx⟩
    have he := (agree _ _ _ _).mp (Global.pin_fixed hp _ _ e.choose_spec hx) k h
    simp [mergePins, h, e, he, outside]

omit hπ hp in
def centre (v : V → Ω → V) (ν : Ω → ℝ) (S : Finset V)
    (c : V → V → Finset V → V → (V → Option V) → ℝ)
    (i a : V) (J : Finset V) (j : V) (z : V → Option V) :=
  if i ∈ S ∧ j ∈ S then c i a (J ∩ S) j (mergePins v ν S z) else
    marginal (v i) (given (outside v J) ν z) a

theorem if_pinned (hx : 0 < ν x) (h : ¬(i ∈ S ∧ j ∈ S)) (a b : V)
    (hb : 0 < prob v ν J j x b) :
    after v ν J i j x a b = prob v ν J i x a := by
  obtain ⟨y,hy,he,ey⟩ := witness hπ hp hx hb
  have ht : after v ν J i j x a b = prob v ν (J.erase j) i y a := by
    rw [after_obs]
    simp only [after, he, ey]
  rw [ht]
  by_cases hi : i ∈ S
  · have hj : j ∉ S := fun hj => h ⟨hi,hj⟩
    have hJ : J.erase j ∩ S = J ∩ S := by
      ext k
      by_cases hk : k = j <;> simp [hk,hj]
    rw [prob_inter hπ hp hy, hJ, prob_inter hπ hp hx]
    simp only [prob, intersect_eq hp hx hy he]
  · rw [frozen hπ hp hy hi, frozen hπ hp hx hi,
      (agree _ _ _ _).mp (Global.pin_fixed hp y x hy hx) i hi]

theorem after_inter (hx : 0 < ν x) (i a b : V) (hb : 0 < prob v ν J j x b) :
    after v ν J i j x a b = after v π (J ∩ S) i j x a b := by
  obtain ⟨y,hy,he,ey⟩ := witness hπ hp hx hb
  have hJ : J.erase j ∩ S = (J ∩ S).erase j := by ext k; simp
  have hh := prob_inter hπ hp hy (J.erase j) i a
  rwa [hJ, after_obs, after_obs, after, after, he, ey, intersect_eq hp hx hy he] at hh


include bds
theorem diff_bound (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) (hx : 0 < ν x) (a b : V) :
    |diff v ν J i j (centre v ν S c i a J j) x a b| ≤
      if i ∈ S ∧ j ∈ S ∧ b ∈ J ∩ S then L n R (i,a) (j,b) else 0 := by
  rw [diff]
  split
  · next hb =>
      rw [centre]
      split
      · next h =>
          rw [after_inter hπ hp hx i a b hb, prefix_obs hp hx]
          simp only [h.1, h.2, true_and]
          exact bds.change _ i (mem_inter.mpr ⟨hi,h.1⟩) j (mem_inter.mpr ⟨hj,h.2⟩)
            hne _ (pin_support hπ hp hx) a b
      · next h =>
          rw [if_pinned hπ hp hx h a b hb, prob, sub_self, abs_zero,
            if_neg fun hh => h ⟨hh.1,hh.2.1⟩]
  · rw [abs_zero]
    split
    · exact L_nonneg bds.pos bds.size_pos _ _
    · exact le_rfl

theorem pin_input (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) (hx : 0 < ν x) (a b : V) :
    |diff v ν J i j (centre v ν S c i a J j) x a b| * prob v ν J j x b ≤
      if i ∈ S then L n R (i,a) (j,b) * (2/n) else 0 := by
  have hν := Global.pin_nonneg hπ hp
  have hn := bds.size_pos
  have h : 0 ≤ prob v ν J j x b := by
    rw [prob, marginal_given]
    exact div_nonneg (sum_nonneg fun y _ => hν y) (sum_nonneg fun y _ => hν y)
  have hl := L_nonneg bds.pos hn (i,a) (j,b)
  refine (mul_le_mul_of_nonneg_right (bds.diff_bound hπ hp hi hj hne hx a b) h).trans ?_
  split
  · next hw =>
      rw [if_pos hw.1, prob_inter hπ hp hx]
      exact mul_le_mul_of_nonneg_left (bds.free _ j (mem_inter.mpr ⟨hj, hw.2.1⟩) x
        (pin_support hπ hp hx) b hw.2.2) hl
  · rw [zero_mul]
    split <;> first | exact le_rfl | positivity

theorem pin_row (hi : i ∈ U) (o : Order U i) (a : V) :
    Row v ν o (fun a j => centre v ν S c i a (o.J j) j) a 16 := by
  intro x hx
  have hn := bds.size_pos
  have hr := bds.pos
  refine (sum_le_sum fun j hj => sum_le_sum fun b _ =>
    bds.pin_input hπ hp (o.target j hj) (o.present j hj) (Ne.symm (mem_erase.mp hj).1) hx a b).trans ?_
  by_cases h : i ∈ S
  · simp only [if_pos h]
    rw [prob_inter hπ hp hx]
    calc
      _ ≤ ∑ j, ∑ b, L n R (i,a) (j,b) * (2/n) :=
        sum_le_univ_sum_of_nonneg fun j => sum_nonneg fun b _ =>
          mul_nonneg (L_nonneg hr hn _ _) (by positivity)
      _ ≤ 8/R * (2/n) := by
        simp_rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (row_sum bds.size bds.large bds.cube i a) (by positivity)
      _ = 16 * (1/(n*R)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (bds.probRange (U ∩ S) i (mem_inter.mpr ⟨hi,h⟩)
        x (pin_support hπ hp hx) a).1 (by norm_num)
  · simp only [if_neg h, sum_const_zero, frozen hπ hp hx h]
    split <;> norm_num


/-- All columns can be retained from the unconditioned estimate. -/
def pinnedTest (bds : Bounds v π n R c) (hπ : ∀ x, 0 ≤ π x) (hp : Global.Pin v π S ν) :
    Tests (cells V) v ν where
  L := bds.test.L
  H := bds.test.H
  w := bds.test.w
  s := bds.test.s
  K := bds.test.K
  L0 := bds.test.L0
  H0 := bds.test.H0
  w0 := bds.test.w0
  s0 := bds.test.s0
  K1 := bds.test.K1
  amp := by
    intro U i hi x hx a
    by_cases h : i ∈ S
    · rw [prob_inter hπ hp hx, prob_inter hπ hp hx, inter_eq_left.mpr (singleton_subset_iff.mpr h)]
      exact bds.amp _ i (mem_inter.mpr ⟨hi,h⟩) _ (pin_support hπ hp hx) a
    · rw [frozen hπ hp hx h, frozen hπ hp hx h]
      exact le_mul_of_one_le_left (by split <;> simp) bds.test.K1
  cell := by
    intro U d hd
    obtain ⟨i,a⟩ := d
    have hi : i ∈ U := (mem_filter.mp hd).2
    let o := Order.ofList hi (U.erase i).toList (nodup_toList _) (toList_toFinset _)
    change Group _ _ _ U i {a} 16 _
    refine ⟨o, (fun a j => centre v ν S c i a (o.J j) j), ?_, ?_⟩
    · exact fun b _ => bds.pin_row hπ hp hi o b
    · intro j hj x hx b
      rw [sum_singleton, col_at (o.present j hj)]
      refine (bds.diff_bound hπ hp (o.target j hj) (o.present j hj)
        (Ne.symm (mem_erase.mp hj).1) hx a b).trans ?_
      split
      · exact le_rfl
      · exact bds.test.L0 _ _
  residualGroup := by
    intro U i hi
    rw [empty_rest U hi]
    let o := Order.ofList hi (U.erase i).toList (nodup_toList _) (toList_toFinset _)
    refine ⟨o, (fun _ _ _ => 0), ?_, ?_⟩
    · simp
    · change ∀ j ∈ U.erase i, ∀ x, 0 < ν x → ∀ b, _ ≤ ∑ d, if
        tag (cells V) (o.J j) j d ∧ b ∈ (cells V).letters d then (0:ℝ) else 0
      simp

omit bds hπ in
theorem pin_cost {ρ : Ω → ℝ} (h : Supported ρ ν)
    (hv : ∀ x y, (∀ i, v i x = v i y) → x = y) :
    Global.cost v ρ ν S = Global.cost v ρ ν univ := by
  apply sum_subset (subset_univ S)
  intro i _ hi
  have he : refresh (outside v {i}) ρ ν = refresh (outside v ∅) ρ ν := by
    apply Partition.same_refresh h
    intro x y hx hy
    refine ⟨fun hxy => ?_, refine_obs v (empty_subset _) _ _⟩
    apply (agree _ _ _ _).mpr
    intro j _
    by_cases e : j = i
    · subst j
      exact (agree _ _ _ _).mp (Global.pin_fixed hp _ _ hx hy) i hi
    · exact (agree _ _ _ _).mp hxy j (by simpa using e)
  rw [EntropyBridge.residual, he]
  exact empty_residual h v (fun x y _ _ => hv x y)

omit hp in
/-- Uniform tensorisation on all free sets, including the empty one. -/
theorem pinned (hv : ∀ x y, (∀ i, v i x = v i y) → x = y)
    (hp : Global.Pin v π S ν) : Global.AT v S ν 150000 := by
  intro ρ h hn
  have ha := (bds.pinnedTest hπ hp).uniform_AT (Global.pin_norm hp)
    (fun x y _ _ => hv x y) bds.small_T bds.small_U
    (lt_of_le_of_lt bds.large_enough (by norm_num)) (div_nonneg (by norm_num) bds.pos.le)
  rw [pin_cost hp h hv]
  exact (ha ρ h hn).trans
    (mul_le_mul_of_nonneg_right bds.constant (Global.cost_nonneg h v _))

end CliqueBounds.Bounds
