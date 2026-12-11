import Mathlib

namespace ROVGRID.Hopf160
set_option warningAsError true

-- Nested averaging projections: F (fiber), G (base orbit), J (global).
-- These are abstract ring identities; concrete partitions are enumerated separately.
variable {R : Type*} [Ring R]

theorem difference_projection (f g : R)
    (hf : f*f=f) (hg : g*g=g) (hfg : f*g=g) (hgf : g*f=g) :
    (f-g)*(f-g)=f-g := by
  calc
    (f-g)*(f-g) = f*f-f*g-g*f+g*g := by noncomm_ring
    _ = f-g := by rw [hf,hfg,hgf,hg]; abel

theorem augmented_projection (f g j : R)
    (hf : f*f=f) (hg : g*g=g) (hj : j*j=j)
    (hfg : f*g=g) (hgf : g*f=g)
    (hfj : f*j=j) (hgj : g*j=j)
    (hjf : j*f=j) (hjg : j*g=j) :
    (f-g+j)*(f-g+j)=f-g+j := by
  have hp := difference_projection f g hf hg hfg hgf
  have hpj : (f-g)*j=0 := by rw [sub_mul,hfj,hgj,sub_self]
  have hjp : j*(f-g)=0 := by rw [mul_sub,hjf,hjg,sub_self]
  calc
    (f-g+j)*(f-g+j) = (f-g)*(f-g)+(f-g)*j+j*(f-g)+j*j := by noncomm_ring
    _ = f-g+j := by rw [hp,hpj,hjp,hj]; abel

theorem nested_difference (f g j : R) :
    (f-g+j)-(f-g)=j := by abel

-- Numerical ranks follow from the specified nested partitions.
theorem rank_arithmetic :
    (8+8+8+16 : ℕ)=40 ∧ (4*40 : ℕ)=160 ∧
    (40-4 : ℕ)=36 ∧ (40-4+1 : ℕ)=37 := by decide

theorem trace_ratios :
    (36:ℚ)/160=9/40 ∧ (37:ℚ)/160-36/160=1/160 := by norm_num

-- A coordinate subset invariant under all base-orbit permutations
-- and containing whole fibers cannot realize either proposed rank.
theorem whole_orbit_obstruction (a b : ℕ) :
    32*a+64*b ≠ 36 ∧ 32*a+64*b ≠ 37 := by omega

#print axioms difference_projection
#print axioms augmented_projection
#print axioms nested_difference
#print axioms rank_arithmetic
#print axioms trace_ratios
#print axioms whole_orbit_obstruction

end ROVGRID.Hopf160
