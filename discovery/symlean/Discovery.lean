import CAS

#cas [factor] (108*x^3 - 224*x^2 + 16*x)
#cas [derive x] (4*x^3 + 4*x)

example (x : ℝ) : 108*x^3 - 224*x^2 + 16*x = 4*x*(x-2)*(27*x-2) := by ring

-- Sum and product of the two normalized projector traces.
#cas [factor] (25600*x^2 - 11680*x + 1332)
example (x : ℝ) : 25600*x^2 - 11680*x + 1332 = (160*x-36)*(160*x-37) := by ring

-- Centered minimal polynomial: two normalized traces are one unit apart.
#cas [factor] ((320*x-73)^2-1)
example (x : ℝ) :
    (320*x-73)^2-1 = 4*(25600*x^2-11680*x+1332) := by ring

-- Rational unit-circle parametrization in the meridional plane.
example (t : ℝ) :
    (1-t^2)^2+4*t^2 = (1+t^2)^2 := by ring

-- Hopf sphere identity before dividing by the squared norm.
example (a b c d : ℝ) :
    (2*(a*c+b*d))^2+(2*(a*d-b*c))^2+
    (a^2+b^2-c^2-d^2)^2 = (a^2+b^2+c^2+d^2)^2 := by ring


-- Nested alphabet containers: stipulated cardinalities, not linguistic ancestry.
#cas [factor] (x^3 - 2*x^2 - x - 1)
#cas [factor] (21*x^2 - 678*x + 192)
#cas [factor] ((x+1)^2-(x-1)^2)
example (x : ℝ) : 21*x^2 - 678*x + 192 = 3*(x-32)*(7*x-2) := by ring
example (x : ℝ) : (x+1)^2-(x-1)^2 = 4*x := by ring
-- Factorial shell arithmetic; no personal name used.
theorem shell_lock : (5 : ℕ).factorial - (4 : ℕ).factorial = 3*32 := by decide
theorem container_lock : (32 : ℕ)^2 = 1024 ∧ 16*17/2 = (136 : ℕ) ∧ 1024-136 = (888 : ℕ) ∧ 74*9 = (666 : ℕ) := by decide
theorem directed_relative_period : Nat.gcd 286 24 = 2 ∧ 286 / Nat.gcd 286 24 = 143 := by decide
theorem diophantine_cutoff (m n : ℤ) (h : 21*m-74*n=6) (hn : 0 ≤ n) (hc : n ≤ 9) : m=32 ∧ n=9 := by omega
#print axioms shell_lock
#print axioms container_lock
#print axioms directed_relative_period
#print axioms diophantine_cutoff
