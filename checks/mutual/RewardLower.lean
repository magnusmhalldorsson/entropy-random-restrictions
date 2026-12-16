import RewardEvent
noncomputable section
namespace Clique.Range
open EntropyBridge Finset Block Real CliqueBounds.Bounds
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {S : Finset V} {i j : V} {R C : ℝ} {x : V → V} {ρ : (V → V) → ℝ}
local notation "N" => (Fintype.card V : ℝ)

theorem endpoint (hR : 1 ≤ R) (hp : Global.Pin v (law V R) S ρ)
    (hi : i ∉ S) (hj : j ∉ S) (hs : ∀ k, k ≠ i → k ≠ j → k ∈ S)
    (hx : 0 < ρ x) (hij : x i = j) (hji : x j = i) (hne : i ≠ j) :
    residual v ρ (law V R) {i} ≤ log (N/R+2) := by
  have hn := size V
  have hr := zero_lt_one.trans_le hR
  have hρ := Global.pin_nonneg (nn R) hp
  have hm := Global.pin_norm hp
  let z := N/R + 2
  have hz : 0 < z := by unfold z; positivity
  have bound (y : V → V) (hy : 0 < ρ y) :
      -log (P R {i} i y (y i)) ≤ log z + ((N/R+countIn i y)/z - 1) := by
    have he := (agree _ _ _ _).mp (Global.pin_fixed hp y x hy hx)
    have hb := price hR hne (show y i = j from (he i hi).trans hij)
      (show y j = i from (he j hj).trans hji)
    have hb' := one_div_pos.mpr (prob_pos R (mem_singleton_self i) y (y i))
    have ht := log_le_sub_one_of_pos (div_pos hb' hz)
    rw [log_div hb'.ne' hz.ne',one_div,log_inv] at ht
    rw [one_div] at hb
    linarith only [ht,div_le_div_of_nonneg_right hb hz.le]
  rw [cost_formula hp]
  simp only [if_neg hi]
  refine (sum_le_sum (s:=univ) (f:=fun y => ρ y * -log (P R {i} i y (y i)))
    (g:=fun y => ρ y * (log z + ((N/R+countIn i y)/z - 1))) fun y _ => ?_).trans ?_
  · rcases (hρ y).eq_or_lt with hy|hy
    · simp only [← hy,zero_mul,le_refl]
    exact mul_le_mul_of_nonneg_left (bound y hy) hy.le
  · simp only [mul_add,mul_sub,← mul_div_assoc,mul_one,sum_add_distrib,sum_sub_distrib,
      ← sum_div,← sum_mul,hm,one_mul]
    have hh := count_expect hR hp hi hj hs hx hij hne
    have hb : (N/R + ∑ y, ρ y * countIn i y) / z ≤ 1 := (div_le_one hz).mpr (by unfold z; linarith)
    change _ ≤ log z
    linarith only [hb]

theorem cheap (hn : 1 < N) (R : ℝ) (i : V) :
    ∃ j, j ≠ i ∧ ∀ x : V → V, P R univ i x j ≤ 1/(N-1) := by
  have hnat : 1 < Fintype.card V := by exact_mod_cast hn
  have hcard : ((univ.erase i).card:ℝ) = N-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub hnat.le,Nat.cast_one]
  have hpos : (univ.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  have sm : ∑ j ∈ univ.erase i, P R univ i id j ≤ ∑ _j ∈ univ.erase i, 1/(N-1) := by
    rw [sum_const,nsmul_eq_mul,hcard,mul_one_div,div_self (sub_pos.mpr hn).ne']
    exact (sum_le_univ_sum_of_nonneg fun j => (prob_pos R (mem_univ i) id j).le).trans_eq
      (total_prob R univ i id)
  obtain ⟨j,hj,hb⟩ := exists_le_of_sum_le hpos sm
  refine ⟨j,(mem_erase.mp hj).1,fun y => ?_⟩
  have ho : outside v univ y = outside v univ id := by funext; simp [outside]
  simpa only [P,prob,ho] using hb

/-- Both lower bounds hold at once. Choosing a least-probable recipient
avoids invoking symmetry, including for rewards larger than n. -/
theorem lower (hn : 1 < N) (hR : 1 ≤ R) (hc : 0 ≤ C)
    (hat : Global.AT v univ (law V R) C) :
    log (N-1) + max 0 (log N - log R) ≤ C * (2 * log (N/R + 2)) := by
  have hn' := size V
  have hr := zero_lt_one.trans_le hR
  let i : V := Classical.arbitrary V
  obtain ⟨j,he,hj⟩ := cheap hn R i
  let x : V → V := fun k => if k = i then j else i
  have hij : x i = j := if_pos rfl
  have hji : x j = i := if_neg he
  let U := univ.erase i
  let S := U.erase j
  have hu : j ∈ U := mem_erase.mpr ⟨he,mem_univ _⟩
  have hi : i ∉ S := fun e => notMem_erase i _ (mem_erase.mp e).2
  have hj' : j ∉ S := notMem_erase _ _
  have hs (k : V) (hki : k ≠ i) (hkj : k ≠ j) : k ∈ S :=
    mem_erase.mpr ⟨hkj,mem_erase.mpr ⟨hki,mem_univ _⟩⟩
  let ρ := given (outside v S) (law V R) (outside v S x)
  have hp : Global.Pin v (law V R) S ρ := ⟨_,mass_pos R S x,rfl⟩
  have hx : 0 < ρ x := by
    unfold ρ given
    rw [if_pos rfl]
    exact div_pos (law_pos R x) (mass_pos R S x)
  have hrho : Supported ρ (law V R) := ⟨Global.pin_nonneg (nn R) hp, nn R, fun y _ => law_pos R y⟩
  have hcost : Global.cost v ρ (law V R) univ ≤ 2 * log (N/R+2) := by
    have hz : ∑ k ∈ S, residual v ρ (law V R) {k} = 0 := by
      refine sum_eq_zero fun k hk => ?_
      rw [cost_formula hp]; simp [hk]
    unfold Global.cost
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hu]
    change (∑ k ∈ S, residual v ρ (law V R) {k}) + _ + _ ≤ _
    rw [hz,zero_add,two_mul]
    exact add_le_add (endpoint hR hp hj' hi (fun k e f => hs k f e) hx hji hij he)
      (endpoint hR hp hi hj' hs hx hij hji he.symm)
  refine le_trans ?_ ((hat ρ hrho (Global.pin_norm hp)).trans (mul_le_mul_of_nonneg_left hcost hc))
  have h1 : mass R U x ≤ 1/(N-1) := by
    unfold U
    rw [ratio R x (mem_univ i),hij,full,mul_one]; exact hj x
  have h2 := log_le_log (mass_pos R U x) h1
  rw [one_div,log_inv] at h2
  have h3 : P R U j x (x j) ≤ 1 := by
    refine (single_le_sum (f:=P R U j x) (fun k _ => (prob_pos R hu x k).le)
      (mem_univ (x j))).trans_eq (total_prob _ _ _ _)
  have h4 := log_le_log (prob_pos R hu x (x j)) ((identities hR).bounds hR hu x (x j)).2
  rw [log_div hr.ne' hn'.ne'] at h4
  have h5 := log_nonpos (prob_pos R hu x (x j)).le h3
  unfold ρ
  rw [total_kl,show S = U.erase j from rfl,ratio R x hu,
    log_mul (prob_pos R hu x (x j)).ne' (mass_pos R U x).ne']
  change _ ≤ -(log (P R U j x (x j)) + _)
  rw [add_max]
  exact max_le (by linarith) (by linarith)
end Clique.Range
