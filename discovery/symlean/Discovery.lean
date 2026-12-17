import CAS
#cas [factor] (-4*x^3+16*x)
#cas [factor] (x^3-4*x^2+3*x)
#cas [factor] ((x+1)^4-(x-1)^4)
#cas [derive x] (x^4/2)
example (x : ℝ) : -4*x^3+16*x = -4*x*(x-2)*(x+2) := by ring
example (x : ℝ) : 1+(x-1)^3-x^2 = x*(x-1)*(x-3) := by ring
example (x : ℝ) : ((x+1)^4-(x-1)^4)/2 = 4*x^3+4*x := by ring
example (a b c d : ℝ) : (2*(a*c+b*d))^2+(2*(a*d-b*c))^2+(a^2+b^2-c^2-d^2)^2=(a^2+b^2+c^2+d^2)^2 := by ring
example : (1024:ℕ)-136=888 := by decide
