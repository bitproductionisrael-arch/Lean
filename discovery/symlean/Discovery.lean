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


-- Directed binary containers: two gates and four position bits per side.
namespace ContainerAudit
def parity (x y : Nat) : Nat :=
  ((x%2)*(y%2)+(x/2%2)*(y/2%2)+(x/4%2)*(y/4%2)+(x/8%2)*(y/8%2))%2
def gate (x y : Nat) : Bool :=
  x/16 == 0 && y/16 == 0 && parity x y == 0
def flip (x : Nat) : Nat := (x+16)%32
def pairs : List (Nat × Nat) :=
  (List.range 32).flatMap fun x => (List.range 32).map fun y => (x,y)
def sector (a b p : Nat) : Nat :=
  (pairs.filter fun z => z.1/16 == a && z.2/16 == b && parity z.1 z.2 == p).length

theorem total_pairs : pairs.length = 1024 := by decide
theorem selected_pairs : (pairs.filter fun z => gate z.1 z.2).length = 136 := by decide
theorem complement_pairs : (pairs.filter fun z => !(gate z.1 z.2)).length = 888 := by decide
theorem sector_counts : sector 0 0 0 = 136 ∧ sector 0 0 1 = 120 ∧
    sector 0 1 0 = 136 ∧ sector 0 1 1 = 120 ∧
    sector 1 0 0 = 136 ∧ sector 1 0 1 = 120 ∧
    sector 1 1 0 = 136 ∧ sector 1 1 1 = 120 := by decide
theorem row_counts : ((List.range 16).map fun x =>
    ((List.range 16).filter fun y => parity x y == 0).length) =
    16 :: List.replicate 15 8 := by decide
theorem flip_involution : ∀ x : Fin 32, flip (flip x.val) = x.val := by decide
theorem flip_preserves_position : ∀ x : Fin 32, flip x.val % 16 = x.val % 16 := by decide
theorem flip_changes_gate : ∀ x : Fin 32, flip x.val / 16 = 1 - x.val / 16 := by decide
theorem flip_preserves_parity : ∀ x y : Fin 32, parity (flip x.val) y.val = parity x.val y.val := by decide
theorem flip_selected_into_complement : ∀ x y : Fin 32,
    gate x.val y.val = true → gate (flip x.val) y.val = false := by decide
theorem flip_image_count :
    ((pairs.filter fun z => gate (flip z.1) z.2).length) = 136 := by decide
theorem shell_split : 3*136 + 4*120 = (888 : Nat) := by decide
theorem structural_bridge (J S : Int) (h : 11*J-74*S=3)
    (hl : 673 ≤ J) (hu : J < 682) : J=673 ∧ S=100 := by omega
theorem offset_identity : (22 : Rat)/7 - 14800/4711 = 6/4711 := by decide
theorem phase_666_888 : (3 : Nat)*888 = 4*666 := by decide
#print axioms total_pairs
#print axioms selected_pairs
#print axioms complement_pairs
#print axioms sector_counts
#print axioms row_counts
#print axioms flip_involution
#print axioms flip_preserves_position
#print axioms flip_changes_gate
#print axioms flip_preserves_parity
#print axioms flip_selected_into_complement
#print axioms flip_image_count
#print axioms shell_split
#print axioms structural_bridge
#print axioms offset_identity
#print axioms phase_666_888
end ContainerAudit
