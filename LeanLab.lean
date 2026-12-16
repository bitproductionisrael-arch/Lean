import Mathlib

namespace LeanLab

theorem arithmetic_smoke : (2 : ℕ) + 2 = 4 := by
  norm_num

theorem algebra_smoke (x : ℚ) : (x + 1)^2 = x^2 + 2*x + 1 := by
  ring

#print axioms arithmetic_smoke
#print axioms algebra_smoke

end LeanLab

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
