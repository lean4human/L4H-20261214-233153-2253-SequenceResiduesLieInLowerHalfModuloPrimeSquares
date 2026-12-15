-- trureturing-ref: 3a898d67aa589499982640f681c2731c0fcd0f8f
import Target
import D5.S3.Weil.PrimeNumberTheorem.MediumPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Sqrt

open Filter Asymptotics
open scoped Topology

theorem eventually_prime_in_short_interval
    (h : (Chebyshev.theta - id) =o[atTop] (id : ℝ → ℝ)) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ p : ℕ, p.Prime ∧ m < p ∧ 5 * p ≤ 7 * m := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h.bound (by norm_num : (0 : ℝ) < 1 / 10))
  obtain ⟨M, hM⟩ := exists_nat_gt (max X 1)
  refine ⟨M, fun m hm => ?_⟩
  have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hx : X ≤ (m : ℝ) := (le_max_left X 1).trans (hM.le.trans hm')
  have hp : 0 < (m : ℝ) := zero_lt_one.trans ((le_max_right X 1).trans_lt (hM.trans_le hm'))
  let y : ℝ := 7 * (m : ℝ) / 5
  have hy : (m : ℝ) ≤ y := by dsimp [y]; linarith
  have hbound (t : ℝ) (ht : X ≤ t) (hpos : 0 ≤ t) :
      |Chebyshev.theta t - t| ≤ t / 10 := by
    have hb := hX t ht
    change ‖Chebyshev.theta t - t‖ ≤ (1 / 10 : ℝ) * ‖t‖ at hb
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hpos] at hb
    linarith
  have hfirst := (abs_le.mp (hbound m hx hp.le)).2
  have hsecond := (abs_le.mp (hbound y (hx.trans hy) (hp.le.trans hy))).1
  have hθ : Chebyshev.theta m < Chebyshev.theta y := by
    dsimp [y] at hsecond
    linarith
  by_contra! no
  have hsame : (⌊y⌋₊ : ℕ).primesLE = m.primesLE := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hpy, hprime⟩
      refine ⟨?_, hprime⟩
      by_contra! hm_lt_p
      have ph : (p : ℝ) ≤ y := (Nat.le_floor_iff (hp.le.trans hy)).1 hpy
      have hlim : (5 * p : ℝ) ≤ 7 * (m : ℝ) := by dsimp [y] at ph; linarith
      have hlimNat : 5 * p ≤ 7 * m := by exact_mod_cast hlim
      exact (not_lt_of_ge hlimNat) (no p hprime hm_lt_p)
    · rintro ⟨hpm, hprime⟩
      exact ⟨hpm.trans ((Nat.le_floor_iff (hp.le.trans hy)).2 hy), hprime⟩
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
    Nat.floor_natCast, hsame] at hθ
  exact lt_irrefl _ hθ

theorem disproof_of_theta_asymptotic
    (h : (Chebyshev.theta - id) =o[atTop] (id : ℝ → ℝ)) : ¬ wishpool_target_prop := by
  obtain ⟨M, hM⟩ := eventually_prime_in_short_interval h
  rintro ⟨a, ha0, haMono, ha⟩
  have hi : ∀ i : ℕ, i ≤ a i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (haMono (Nat.lt_succ_self i)))
  let i := M ^ 2 + 1
  have hpos : 1 ≤ i := by dsimp [i]; omega
  let m := (a i).sqrt
  have hsq : M * M ≤ a i := by
    have hh : M ^ 2 + 1 ≤ a i := hi i
    rw [pow_two] at hh
    omega
  obtain ⟨p, hp, hlt, hup⟩ := hM m (Nat.le_sqrt.2 hsq)
  have hlow : a i < p ^ 2 := by simpa [pow_two, m] using Nat.sqrt_lt.1 hlt
  have hmul := Nat.mul_self_le_mul_self hup
  have hbound := Nat.sqrt_le (a i)
  dsimp [m] at hmul
  have hupper : p ^ 2 ≤ 2 * a i := by nlinarith
  have hs := (ha i hpos p hp).2
  rw [Nat.mod_eq_of_lt hlow] at hs
  exact (not_lt_of_ge hupper) hs


theorem theta_asymptotic_of_medium_bound
    (hmed : ∃ c > 0, (Chebyshev.psi - id) =O[atTop]
      fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) :
    (Chebyshev.theta - id) =o[atTop] (id : ℝ → ℝ) := by
  obtain ⟨c, hc, hb⟩ := hmed
  have hlog : Tendsto (fun x : ℝ => Real.log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hprod : Tendsto (fun x : ℝ => c * Real.log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 hlog
  have hExp : Tendsto (fun x : ℝ => Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hprod)
  have hSmall : (fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) =o[atTop]
      (id : ℝ → ℝ) := by
    have he := (isLittleO_one_iff ℝ).2 hExp
    exact ((isBigO_refl (id : ℝ → ℝ) atTop).mul_isLittleO he).congr_right (by simp)
  have hPsi := hb.trans_isLittleO hSmall
  have hSqrt : Real.sqrt =o[atTop] (id : ℝ → ℝ) := by
    apply isLittleO_of_tendsto' (Eventually.of_forall fun x hx => by simpa [id] using congrArg Real.sqrt hx)
    apply (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    change x ^ (-(1 / 2 : ℝ)) = Real.sqrt x / x
    rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow, Real.sqrt_div_self]
  have hDelta := Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hSqrt
  exact (hPsi.sub hDelta).congr_left (fun x => by change Chebyshev.psi x - x -
      (Chebyshev.psi x - Chebyshev.theta x) = Chebyshev.theta x - x; ring)

theorem disproof_of_medium_bound
    (hmed : ∃ c > 0, (Chebyshev.psi - id) =O[atTop]
      fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) :
    ¬ wishpool_target_prop :=
  disproof_of_theta_asymptotic (theta_asymptotic_of_medium_bound hmed)


theorem wishpool_disproof : ¬ wishpool_target_prop :=
  disproof_of_medium_bound MediumPNT
