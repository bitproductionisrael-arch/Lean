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



-- Independent algebraic exploration of triangular and cubic closure.
#cas [factor] (x^4-4*x^3+3*x^2)
#cas [factor] (-2*x^4+4*x^3+4*x^2+6*x)
#cas [factor] (4*x^6-8*x^5-12*x^4+2*x^3-6*x^2)
#cas [factor] (-x^8+8*x^6+7*x^4+8*x^3-4*x^2-6*x)

namespace TriangularClosure
def M (a : ℝ) : ℝ := 2*a^3+1
def D (a : ℝ) : ℝ := 2*a^2
noncomputable def T (n : ℝ) : ℝ := n*(n+1)/2

theorem center_factor (a : ℝ) :
    2*(T (a^2+1)-M a) = a^2*(a-3)*(a-1) := by
  unfold T M
  ring

theorem gap_factor (a : ℝ) :
    2*(T ((a+1)^2)-T (a^2+1)-a^4) =
      -2*a*(a-3)*(a^2+a+1) := by
  unfold T
  ring

theorem difference_factor (a : ℝ) :
    2*((M a)^2-(D a)^2-T (M a+D a)) =
      2*a^2*(a-3)*(2*a^3+2*a^2+1) := by
  unfold M D T
  ring

theorem sum_factor (a : ℝ) :
    2*((M a)^2+(D a)^2-T (a^4)-T (2*a+1)) =
      -a*(a-3)*(a^6+3*a^5+a^4+3*a^3+2*a^2-2*a-2) := by
  unfold M D T
  ring

theorem lower_triangle_factor (a : ℝ) :
    2*(T (M a-D a)-(M a-D a)*(D a+1)) =
      2*a^2*(a-3)*(2*a^3-2*a^2+1) := by
  unfold M D T
  ring

theorem sum_difference_gap (a : ℝ) :
    ((M a)^2+(D a)^2)-((M a)^2-(D a)^2) = 8*a^4 := by
  unfold M D
  ring

theorem progression_first (k : ℝ) :
    T (9*k+1) = 1+27*(3*k^2+k)/2 := by
  unfold T
  ring

theorem progression_second (k : ℝ) :
    T (9*k+7) = 1+27*(3*k^2+5*k+2)/2 := by
  unfold T
  ring

theorem selected_values :
    M 3=55 ∧ D 3=18 ∧ M 3-D 3=37 ∧ M 3+D 3=73 ∧
    T 10=55 ∧ T 16=136 ∧ T 37=703 ∧ T 73=2701 ∧
    (M 3)^2-(D 3)^2=2701 ∧ (M 3)^2+(D 3)^2=3349 ∧
    T 81+T 7=3349 ∧ (17:ℝ)*197=3349 := by
  norm_num [M,D,T]

#print axioms center_factor
#print axioms gap_factor
#print axioms difference_factor
#print axioms sum_factor
#print axioms lower_triangle_factor
#print axioms sum_difference_gap
#print axioms progression_first
#print axioms progression_second
#print axioms selected_values
end TriangularClosure
