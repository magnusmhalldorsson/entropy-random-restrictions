import LiveProof

/-!
# Existence of admissible deletion weights

At every site j, observing another site i is less informative than
observing the entire exterior of j. Summing these inequalities yields
the strict projection estimate needed by the deletion rule.
-/
noncomputable section
namespace Live
open EntropyBridge PairProjection Finset

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {μ ρ : (V → A) → ℝ}

theorem sum_pairs (n : ℝ) (hn : (Fintype.card V : ℝ) = n) (hk : 1 < n)
    (M e : V → ℝ) (D : ℝ) (pair : ∀ i j, i ≠ j → M i + e j ≤ D) :
    ∑ i, M i + ∑ i, e i ≤ n * D := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0:ℝ) < Fintype.card V by linarith))
  have step (i : V) : (n - 1) * M i + (∑ j, e j - e i) ≤ (n - 1) * D := by
    have hh := sum_le_sum (s := univ.erase i) fun j hj => pair i j (mem_erase.mp hj).1.symm
    rw [sum_add_distrib, sum_erase_eq_sub (f := e) (mem_univ i)] at hh
    simp only [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos (α := V)), Nat.cast_one, hn] at hh
    exact hh
  have hh := sum_le_sum (s := univ) fun i _ => step i
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, hn] at hh
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hk)).mp
  linarith only [hh]

theorem projection_sum (hk : 1 < (Fintype.card V : ℝ)) (h : Supported ρ μ) (a : A) :
    (∑ i, kl (marginal (fun z => z i) ρ) (marginal (fun z => z i) μ)) +
      ∑ j, kl ρ (refresh (fun z => Function.update z j a) ρ μ) ≤
        (Fintype.card V : ℝ) * kl ρ μ := by
  refine sum_pairs _ rfl hk _ _ _ ?_
  intro i j hne
  let f := fun z : V → A => Function.update z j a
  let g := fun z : V → A => z i
  have hh := kl_marginal_le (h.map f) g
  have he : g ∘ f = g := by funext z; simp [g, f, hne]
  rw [marginal_comp, marginal_comp, he] at hh
  exact (add_le_add hh le_rfl).trans_eq (kl_chain h f).symm

theorem projection_weights (hk : 1 < (Fintype.card V : ℝ)) {C : ℝ} (hC : 1 ≤ C)
    {a : A} (hA : Terminal.Weighted μ a (fun _ => C)) :
    ∃ r : V → ℝ, (∀ i, 0 ≤ r i) ∧ 1 < ∑ i, r i ∧ Projection μ (fun i z => z i) r := by
  let n := (Fintype.card V : ℝ)
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hp : 0 < n*C - 1 := sub_pos.mpr (hC.trans_lt (lt_mul_of_one_lt_left hc hk))
  refine ⟨fun _ => C/(n*C-1), fun _ => (div_pos hc hp).le, ?_, ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, lt_div_iff₀ hp]
    change 1 * (n*C-1) < n*C
    linarith
  · intro ρ h hn
    have he := hA ρ h hn
    rw [← mul_sum] at he
    have hh := mul_le_mul_of_nonneg_left (projection_sum hk h a) hc.le
    rw [← mul_sum, div_mul_eq_mul_div, div_le_iff₀ hp]
    dsimp [n]
    linarith only [he, hh]

end Live
