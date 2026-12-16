import CAS
import Mathlib.NumberTheory.LucasLehmer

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
-- Kernel reduction of the 32×32 finite enumeration needs more depth.
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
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
theorem offset_identity : (22 : Rat)/7 - 14800/4711 = 6/4711 := by norm_num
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

-- Pythagorean closure: exact primality criterion, not a next-prime predictor.
namespace PythagoreanClosure

#cas [factor] (x^2-y^2)

theorem difference_of_squares (j b c : ℤ) (h : j^2+b^2=c^2) :
    (c-b)*(c+b)=j^2 := by
  nlinarith

-- Positive odd factors d,e with d<e give an integral right triangle.
theorem odd_factor_to_triangle (j d e : ℤ) (hd : 0 < d) (hde : d < e)
    (hdodd : d % 2 = 1) (heodd : e % 2 = 1) (h : d*e=j^2) :
    ∃ b c : ℤ, 0 < b ∧ b < c ∧ c-b=d ∧ c+b=e ∧ j^2+b^2=c^2 := by
  let b : ℤ := (e-d)/2
  let c : ℤ := (e+d)/2
  have hb : 2*b=e-d := by dsimp [b]; omega
  have hc : 2*c=e+d := by dsimp [c]; omega
  have hgap : c-b=d := by omega
  have hsum : c+b=e := by omega
  refine ⟨b,c,by omega,by omega,hgap,hsum,?_⟩
  have hprod : (c-b)*(c+b)=j^2 := by rw [hgap,hsum,h]
  nlinarith

-- The divisor d=1 is the universal closure. Any second gap detects compositeness.
theorem prime_iff_unique_gap (j : ℕ) (hj : 2 ≤ j) :
    Nat.Prime j ↔ ∀ d : ℕ, d < j → d ∣ j^2 → d=1 := by
  constructor
  · intro hp d hlt hd
    obtain ⟨k,hk,hdk⟩ := (Nat.dvd_prime_pow hp).mp hd
    interval_cases k
    · simpa using hdk
    · simp at hdk
      omega
    · have hsq : j ≤ j^2 := by nlinarith
      omega
  · intro h
    refine Nat.prime_def_lt.mpr ⟨hj, ?_⟩
    intro d hd hdvd
    apply h d hd
    exact hdvd.trans (by exact ⟨j, by ring⟩)

def latticeJ (n : ℕ) : ℕ := 74*n+7
def latticeS (n : ℕ) : ℕ := 11*n+1

theorem lattice_identity (n : ℕ) : 11*latticeJ n = 74*latticeS n+3 := by
  unfold latticeJ latticeS
  ring

theorem lattice_odd (n : ℕ) : latticeJ n % 2 = 1 := by
  unfold latticeJ
  omega

theorem lattice_prime_iff_gap (n : ℕ) :
    Nat.Prime (latticeJ n) ↔
      ∀ d : ℕ, d < latticeJ n → d ∣ (latticeJ n)^2 → d=1 := by
  apply prime_iff_unique_gap
  unfold latticeJ
  omega

theorem cutoff_triangle :
    (385 : ℕ)^2+552^2=673^2 ∧ 23^2+12^2=(673 : ℕ) ∧ latticeJ 9=673 := by
  decide

theorem cutoff_prime : Nat.Prime (latticeJ 9) := by
  have h : latticeJ 9 = 673 := by decide
  rw [h]
  decide +kernel

#print axioms difference_of_squares
#print axioms odd_factor_to_triangle
#print axioms prime_iff_unique_gap
#print axioms lattice_identity
#print axioms lattice_odd
#print axioms lattice_prime_iff_gap
#print axioms cutoff_triangle
#print axioms cutoff_prime
end PythagoreanClosure

-- Record-prime obstruction: the fixed 74n+7 lattice misses all Mersenne
-- primes except 7. This is a restriction, not a claim to a new primality test.
namespace MersenneClosureAudit

theorem phase_period : (2 : ZMod 37)^36 = 1 := by decide
theorem phase_residue :
    ∀ r : Fin 36, (2 : ZMod 37)^r.val = 8 → r.val = 3 := by decide

theorem lattice_exponent (n p : ℕ)
    (h : 2^p = PythagoreanClosure.latticeJ n + 1) : p % 36 = 3 := by
  unfold PythagoreanClosure.latticeJ at h
  have hc := congrArg (fun x : ℕ => (x : ZMod 37)) h
  push_cast at hc
  have h74 : (74 : ZMod 37) = 0 := by decide
  rw [h74, zero_mul, zero_add] at hc
  have hc' : (2 : ZMod 37)^p = 8 := by
    calc
      (2 : ZMod 37)^p = 7+1 := hc
      _ = 8 := by decide
  have hper : (2 : ZMod 37)^p = (2 : ZMod 37)^(p%36) := by
    calc
      (2 : ZMod 37)^p =
          (2 : ZMod 37)^(p%36+36*(p/36)) := by rw [Nat.mod_add_div]
      _ = (2 : ZMod 37)^(p%36) := by
        rw [pow_add, pow_mul, phase_period, one_pow, mul_one]
  exact phase_residue ⟨p%36, Nat.mod_lt _ (by decide)⟩ (hper.symm.trans hc')

theorem lattice_mersenne_only_seven (n p : ℕ)
    (h : mersenne p = PythagoreanClosure.latticeJ n)
    (hp : Nat.Prime (mersenne p)) : p=3 := by
  have hpos : 0 < (2:ℕ)^p := by positivity
  have he : 2^p = PythagoreanClosure.latticeJ n + 1 := by
    unfold mersenne at h
    omega
  have hm := lattice_exponent n p he
  have hd : 3 ∣ p := by omega
  have hpp : Nat.Prime p := Nat.Prime.of_mersenne hp
  rcases (Nat.dvd_prime hpp).mp hd with hh | hh
  · omega
  · omega

-- Norm-one hyperbola: doubling preserves the norm and induces the
-- classical Lucas-Lehmer trace recurrence, not a new record-prime algorithm.
theorem hyperbolic_norm (a b : ℤ) :
    (a^2+3*b^2)^2-3*(2*a*b)^2=(a^2-3*b^2)^2 := by ring

theorem double_trace (a b : ℤ) (h : a^2-3*b^2=1) :
    2*(a^2+3*b^2)=(2*a)^2-2 := by nlinarith

#print axioms phase_period
#print axioms phase_residue
#print axioms lattice_exponent
#print axioms lattice_mersenne_only_seven
#print axioms hyperbolic_norm
#print axioms double_trace
end MersenneClosureAudit


-- Symbolic factor identity for the fixed-scale ratio; not a derivation of scale.
#cas [factor] (32*x^3 + 2*x - 111)
example (x : ℚ) : 32*x^3 + 2*x - 111 = (2*x-3)*((4*x+3)^2+28) := by ring


namespace IntegrationKernelCore
theorem shell_poly (r : ℚ) :
    (2*r+1)^4-(2*r-1)^4 = 64*r^3+16*r := by ring
theorem ratio_unique (a : ℚ) (h : 32*a^3+2*a=111) :
    a = 3/2 := by
  have hz : (2*a-3)*((4*a+3)^2+28)=0 := by
    linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h2
  · linarith
  · nlinarith [sq_nonneg (4*a+3)]
theorem counts_from_orbit_types (s l total : ℕ)
    (hs : s=16) (hl : l=120) (ht : total=4*s+8*l) :
    total=1024 ∧ s+l=136 ∧ total-(s+l)=888 := by omega
#print axioms shell_poly
#print axioms ratio_unique
#print axioms counts_from_orbit_types
end IntegrationKernelCore

-- ROVGRID 1.2 integration audit: finite certificates, not a lattice isometry.
namespace IntegrationAudit
open BigOperators
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
-- Kernel reduction audit: preserve finite statements and check axiom reports.
def arity : Nat := 3
def source : Nat := 1
def binary : Nat := arity-source
def width : Nat := binary^arity
def size : Nat := binary^(arity+source)
def full : Nat := binary^width-source
def b (x i : Nat) : Nat := (x / binary^i) % binary
def affine (a v : Nat) : Nat :=
  (b a arity + ∑ i : Fin arity, b a i.val * b v i.val) % binary
def word (a : Nat) : Nat := ∑ v : Fin width, affine a v.val * binary^v.val
def words : Finset Nat := (Finset.range size).image word
def wt (x : Nat) : Nat := ∑ i : Fin width, b x i.val
def cuts : Finset Nat := words.filter (fun h => binary * wt h = width)
def split (h : Nat) : Finset Nat := {0,h,Nat.xor h full,full}
def label (h u : Nat) : Nat :=
  min (min u (Nat.xor u h)) (min (Nat.xor u (Nat.xor h full)) (Nat.xor u full))
def upper (h : Nat) : Finset Nat := (Finset.range (full+1)).image (label h)
def states (h : Nat) : Finset (Nat × Nat) := words.product (upper h)
def torsion (h : Nat) : Finset (Nat × Nat) :=
  (states h).filter (fun z => label h z.1 = 0)
def glue (h : Nat) : Finset Nat := words.image (label h)
def tr (t w : Nat) : Nat := ∑ i : Fin width, b w i.val * binary^(Nat.xor i.val t)
def swap (h t : Nat) (z : Nat × Nat) : Nat × Nat :=
  (tr t z.1, label h (tr t z.2))
def orbits (h t : Nat) : Finset (Finset (Nat × Nat)) :=
  (torsion h).image (fun z => {z,swap h t z})
def pdot (x d : Nat) : Nat :=
  (∑ i : Fin (arity+source), b x i.val * b d i.val) % binary
def encode (u v : Nat) : Nat × Nat :=
  let d := Nat.xor u v
  if d = 0 then (u,d) else
    let j := Nat.log2 d
    let e := b u j
    let r := if e = 0 then u else Nat.xor u d
    (Nat.xor r (((pdot r d + e) % binary) * binary^j), d)
def decode (x d : Nat) : Nat × Nat :=
  if d = 0 then (x,x) else
    let j := Nat.log2 d
    let r := if b x j = 0 then x else Nat.xor x (binary^j)
    let u := if pdot x d = 0 then r else Nat.xor r d
    (u,Nat.xor u d)
theorem affine_cut_count : cuts.card = 14 := by decide +kernel
theorem glue_and_torsion_counts : ∀ h : Fin (full+1), h.val ∈ cuts →
    (glue h.val).card = binary^binary ∧
    (states h.val).card = binary^width * binary^binary ∧
    (torsion h.val).card = binary^width := by
  intro h hh
  have hc : h.val = 15 ∨ h.val = 51 ∨ h.val = 60 ∨ h.val = 85 ∨ h.val = 90 ∨ h.val = 102 ∨ h.val = 105 ∨ h.val = 150 ∨ h.val = 153 ∨ h.val = 165 ∨ h.val = 170 ∨ h.val = 195 ∨ h.val = 204 ∨ h.val = 240 := by
    have aux : ∀ x : Fin (full+1), x.val ∈ cuts → x.val = 15 ∨ x.val = 51 ∨ x.val = 60 ∨ x.val = 85 ∨ x.val = 90 ∨ x.val = 102 ∨ x.val = 105 ∨ x.val = 150 ∨ x.val = 153 ∨ x.val = 165 ∨ x.val = 170 ∨ x.val = 195 ∨ x.val = 204 ∨ x.val = 240 := by decide +kernel
    exact aux h hh
  rcases hc with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;> rw [h1] <;> decide +kernel
theorem exchange_count : ∀ h : Fin (full+1), h.val ∈ cuts →
    ∀ t : Fin width, tr t.val h.val = Nat.xor h.val full →
    (orbits h.val t.val).card = 136 := by
  intro h hh t ht
  have hc : h.val = 15 ∨ h.val = 51 ∨ h.val = 60 ∨ h.val = 85 ∨ h.val = 90 ∨ h.val = 102 ∨ h.val = 105 ∨ h.val = 150 ∨ h.val = 153 ∨ h.val = 165 ∨ h.val = 170 ∨ h.val = 195 ∨ h.val = 204 ∨ h.val = 240 := by
    have aux : ∀ x : Fin (full+1), x.val ∈ cuts → x.val = 15 ∨ x.val = 51 ∨ x.val = 60 ∨ x.val = 85 ∨ x.val = 90 ∨ x.val = 102 ∨ x.val = 105 ∨ x.val = 150 ∨ x.val = 153 ∨ x.val = 165 ∨ x.val = 170 ∨ x.val = 195 ∨ x.val = 204 ∨ x.val = 240 := by decide +kernel
    exact aux h hh
  rcases hc with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;> rw [h1] at ht ⊢ <;> revert ht <;> fin_cases t <;> decide +kernel
theorem inverse_certificate : ∀ u v : Fin size,
    decode (encode u.val v.val).1 (encode u.val v.val).2 = (u.val,v.val) := by
  intro u v
  fin_cases u <;> fin_cases v <;> decide +kernel
theorem selector_certificate : ∀ u v : Fin size,
    pdot (encode u.val v.val).1 (encode u.val v.val).2 = 0 ↔ u.val ≤ v.val := by
  intro u v
  fin_cases u <;> fin_cases v <;> decide +kernel
def positive : Finset Int := (Finset.range size).image (fun (x : Nat) => Int.ofNat x + 1)
def signed : Finset Int := positive ∪ positive.image (fun x => -x)
def square : Finset (Int × Int) := signed.product signed
def orbit (z : Int × Int) : Finset (Int × Int) :=
  {(z.1,z.2),(-z.1,z.2),(z.1,-z.2),(-z.1,-z.2),
   (z.2,z.1),(-z.2,z.1),(z.2,-z.1),(-z.2,-z.1)}
def squareOrbits : Finset (Finset (Int × Int)) := square.image orbit
theorem square_partition :
    square.card = 1024 ∧ squareOrbits.card = 136 ∧
    (squareOrbits.filter (fun o => o.card = 4)).card = 16 ∧
    (squareOrbits.filter (fun o => o.card = 8)).card = 120 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem partition_counts (h : Fin (full+1)) (hh : h.val ∈ cuts) :
    (states h.val).card - squareOrbits.card = 888 := by
  rw [(glue_and_torsion_counts h hh).2.1, square_partition.2.1]
  decide
-- This does not assert a canonical chart, lattice isometry or a forced shell equation.
#print axioms affine_cut_count
#print axioms glue_and_torsion_counts
#print axioms exchange_count
#print axioms inverse_certificate
#print axioms selector_certificate
#print axioms square_partition
#print axioms partition_counts
end IntegrationAudit
