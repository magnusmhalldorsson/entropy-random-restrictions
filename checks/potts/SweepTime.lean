import SweepColumn
/-! # A finite number of sweeps and uniform parameter selection
One sweep is one more step than the number of active blocks. The base
coefficient decays to a fixed floor while the score coefficient grows.
Choose the witness size before the absolute scale, then take p small. -/
noncomputable section
open Finset EntropyBridge
namespace Sweep
variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
  {U : Finset V} {ε L a b C : ℝ} {m : ℕ} {z : V → ℝ} {B : Finset (Finset V)}
variable {Ω X : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    {v : V → Ω → X} {μ ρ : Ω → ℝ}

open Real
lemma iterate (r : Rules v μ J m L C) (t : Blocks J U m ε z B)
    (he : 0 ≤ ε) (hc : 128*C*ε ≤ 1) {K : ℝ} (hk : 4*C ≤ K)
    (bd : Bound v μ U (fun _ => K)) (T : ℕ) :
    Bound v μ U (price (4*C + K*exp (-(T:ℝ)/4)) (2*K*exp (T*rate L)) z) := by
  let N := count B
  have hn : 0 < N := by unfold N count; positivity
  have hn' : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h0 : 0 < K := by linarith [r.one]
  have hL : 0 ≤ rate L := by unfold rate; linarith [r.lpos]
  have aux (n : ℕ) : Bound v μ U
      (price (4*C + K*exp (-(n:ℝ)/N/4)) (2*K*exp ((n:ℝ)/N*rate L)) z) := by
    induction n with
    | zero =>
      intro ρ h
      refine (bd ρ h).trans (sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right ?_ (Global.residual_nonneg h _ _))
      simp only [price,Nat.cast_zero,neg_zero,zero_div,zero_mul,exp_zero,mul_one]
      linarith [r.one,mul_nonneg h0.le (t.pos i)]
    | succ n ih =>
      have ha : 4*C ≤ 4*C + K*exp (-(n:ℝ)/N/4) := le_add_of_nonneg_right (by positivity)
      have hb : 4*C + K*exp (-(n:ℝ)/N/4) ≤ 2*K*exp ((n:ℝ)/N*rate L) := by
        have h1 := exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (Nat.cast_nonneg n)) hn.le) (by norm_num : (0:ℝ) ≤ 4))
        have h2 := Real.one_le_exp_iff.mpr (show 0 ≤ (n:ℝ)/N*rate L by positivity)
        nlinarith
      refine advance r t he hc ha hb ih ?_ ?_
      · rw [Nat.cast_succ,show -((n:ℝ)+1)/N/4 = -(n:ℝ)/N/4 + (-1/N/4) by ring, exp_add]
        have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-1/N/4)) hn.le
        rw [mul_add,mul_one, ← mul_div_assoc, mul_div_cancel₀ _ hn.ne'] at hh
        change N * _ - _ ≤ N * _
        linarith only [r.one,mul_le_mul_of_nonneg_left hh
          (show 0 ≤ K*exp (-(n:ℝ)/N/4) by positivity)]
      · rw [Nat.cast_succ,show ((n:ℝ)+1)/N*rate L = (n:ℝ)/N*rate L + rate L/N by ring,exp_add]
        have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (rate L/N)) hn.le
        rw [mul_add,mul_one,mul_div_cancel₀ _ hn.ne'] at hh
        change N * _ + _ ≤ N * _
        linarith only [mul_le_mul_of_nonneg_left hh
          (show 0 ≤ K*exp ((n:ℝ)/N*rate L) by positivity)]
  have H := aux (T * (B.card+1))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,show (B.card:ℝ)+1 = N from rfl,
    ← neg_mul,mul_div_cancel_right₀ _ hn.ne',mul_div_cancel_right₀ _ hn.ne'] at H
  exact H

/-- Choose the witness size before the time and retention probability. -/
lemma schedule (A L : ℝ) (_hL : 0 ≤ L) :
    ∃ m : ℕ, ∀ D : ℝ, 0 ≤ D → ∃ (T : ℕ) (p : ℝ), 0 < p ∧ p ≤ 1 ∧
      exp (-(T:ℝ)/4) + 2*exp (T*rate L)*(D*(p^m+p^m)) ≤ p^A/2 := by
  let H := 8*(|A|+1)
  have hh : 0 < H := by unfold H; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (H*(rate L+1)+A)
  refine ⟨m,fun D hd => ?_⟩
  obtain ⟨T,hT⟩ := exists_nat_gt (32 * (1+4*D))
  have ht := Nat.cast_nonneg (α := ℝ) T
  let x := -(T:ℝ)/H
  have hx : x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hh.le
  refine ⟨T,exp x,exp_pos _,exp_le_one_iff.mpr hx,?_⟩
  have h1 : -(T:ℝ)/4 ≤ x*A - (T:ℝ)/8 := by
    unfold x
    field_simp
    have h : 8*A ≤ H := by unfold H; linarith [le_abs_self A]
    nlinarith
  have h2 : (T:ℝ)*rate L + m*x ≤ x*A - (T:ℝ)/8 := by
    have eq : x * H = -(T:ℝ) := div_mul_cancel₀ _ hh.ne'
    nlinarith only [ht, mul_le_mul_of_nonpos_right hm.le hx,eq,
      congrArg (fun u => u * rate L) eq]
  rw [← exp_mul,← exp_nat_mul]
  calc
    _ = exp (-(T:ℝ)/4) + 4*D*exp ((T:ℝ)*rate L + m*x) := by rw [exp_add]; ring
    _ ≤ exp (x*A-T/8) + 4*D*exp (x*A-T/8) :=
      add_le_add (exp_le_exp.mpr h1) (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h2) (by positivity))
    _ = (1+4*D)*exp (x*A)/exp (T/8) := by rw [exp_sub]; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (exp_pos _)]
      have h : 2*(1+4*D) ≤ exp ((T:ℝ)/8) := by linarith [add_one_le_exp ((T:ℝ)/8)]
      linarith only [mul_le_mul_of_nonneg_right h (exp_pos (x*A)).le]
end Sweep
