import Mathlib

namespace ROVGRID

set_option warningAsError true

def F (n : ℚ) : ℚ := 4 * n^3 + 4 * n

def T (n : ℚ) : ℚ := n * (n + 1) / 2

def R (n : ℚ) : ℚ := (2 * n)^2 - T n

-- Two exact representations of the four-dimensional shell polynomial.
theorem shell_polynomial (n : ℚ) :
    F n = ((n + 1)^4 - (n - 1)^4) / 2 := by
  unfold F
  ring

theorem cyclotomic_difference (n : ℚ) :
    F n = (n^2 + n + 1)^2 - (n^2 - n + 1)^2 := by
  unfold F
  ring

theorem remainder_polynomial (n : ℚ) :
    R n = (7 * n^2 - n) / 2 := by
  unfold R T
  ring

-- Factorization of the intersection equation on all rational inputs.
theorem balance_factor (k : ℚ) :
    F (3*k) - R (8*k) = 4*k*(k-2)*(27*k-2) := by
  unfold F R T
  ring

-- The rational domain has THREE roots; the positive integer domain has ONE.
theorem rational_roots (k : ℚ) :
    F (3*k) = R (8*k) ↔ k = 0 ∨ k = 2 ∨ k = 2/27 := by
  constructor
  · intro h
    have hz : 4*k*(k-2)*(27*k-2) = 0 := by
      rw [← balance_factor k, h, sub_self]
    rcases mul_eq_zero.mp hz with hl | hr
    · rcases mul_eq_zero.mp hl with h4k | hk2
      · left; linarith
      · right; left; linarith
    · right; right; linarith
  · intro h
    rcases h with h0 | h2 | h27
    · subst k; norm_num [F, R, T]
    · subst k; norm_num [F, R, T]
    · rw [h27]; norm_num [F, R, T]

theorem unique_positive_integer (k : ℤ) (hk : 0 < k) :
    F (3*(k : ℚ)) = R (8*(k : ℚ)) ↔ k = 2 := by
  constructor
  · intro h
    have hz : (4 : ℚ)*(k : ℚ)*((k : ℚ)-2)*(27*(k : ℚ)-2) = 0 := by
      rw [← balance_factor (k : ℚ), h, sub_self]
    have hzInt : (4 : ℤ)*k*(k-2)*(27*k-2) = 0 := by
      exact_mod_cast hz
    rcases mul_eq_zero.mp hzInt with hl | hr
    · rcases mul_eq_zero.mp hl with h4k | hk2
      · omega
      · omega
    · omega
  · intro h
    subst k
    norm_num [F, R, T]

theorem core_values :
    F 6 = 888 ∧ R 16 = 888 ∧ T 16 = 136 ∧
      (32 : ℚ)^2 = 1024 ∧ (24 : ℚ)*37 = 888 := by
  norm_num [F, R, T]

theorem core_identity : (32 : ℚ)^2 = T 16 + F 6 := by
  norm_num [F, T]

#print axioms shell_polynomial
#print axioms cyclotomic_difference
#print axioms remainder_polynomial
#print axioms balance_factor
#print axioms rational_roots
#print axioms unique_positive_integer
#print axioms core_values
#print axioms core_identity

end ROVGRID
