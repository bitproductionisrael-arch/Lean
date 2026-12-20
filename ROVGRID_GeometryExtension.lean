import Mathlib

namespace ROVGRID.GeometryExtension

set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 0

-- 1. A combinatorial unit cell from eight hypercube edge directions.
abbrev EdgeCode := Fin 8 × (Fin 7 → Bool)

theorem edge_code_card : Fintype.card EdgeCode = 1024 := by
  norm_num [EdgeCode, Fintype.card_fun]

-- Signed coordinate grid: 16 magnitudes and two signs on each axis.
abbrev Axis := Fin 16 × Bool
abbrev SquareGrid := Axis × Axis

theorem square_grid_card : Fintype.card SquareGrid = 1024 := by
  norm_num [SquareGrid, Axis]

def representatives : Finset (Fin 16 × Fin 16) :=
  Finset.univ.filter (fun x => x.1 ≤ x.2)

theorem representative_card : representatives.card = 136 := by
  decide

def canonicalPair (x : SquareGrid) : Fin 16 × Fin 16 :=
  (min x.1.1 x.2.1, max x.1.1 x.2.1)

theorem canonicalPair_mem (x : SquareGrid) :
    canonicalPair x ∈ representatives := by
  simp only [representatives, Finset.mem_filter, Finset.mem_univ, true_and, canonicalPair]
  exact le_trans (min_le_left _ _) (le_max_left _ _)

theorem canonicalPair_surj (p : Fin 16 × Fin 16) (hp : p ∈ representatives) :
    ∃ x : SquareGrid, canonicalPair x = p := by
  have h : p.1 ≤ p.2 := by simpa [representatives] using hp
  refine ⟨((p.1, false), (p.2, false)), ?_⟩
  simp [canonicalPair, min_eq_left h, max_eq_right h]

theorem grid_remainder :
    Fintype.card SquareGrid - representatives.card = 888 := by
  rw [square_grid_card, representative_card]

-- 2. Reversible relabeling of 30 four-phase and 96 eight-phase blocks.
-- The eight-phase labels are encoded as two branches of four labels.
abbrev OldLabels := (Fin 30 × Fin 4) ⊕ (Fin 96 × (Bool × Fin 4))
abbrev FoldedBlocks := Fin 30 ⊕ (Fin 96 × Bool)
abbrev NewLabels := FoldedBlocks × Fin 4

def foldEquiv : OldLabels ≃ NewLabels where
  toFun
    | Sum.inl (j, p) => (Sum.inl j, p)
    | Sum.inr (j, b, p) => (Sum.inr (j, b), p)
  invFun
    | (Sum.inl j, p) => Sum.inl (j, p)
    | (Sum.inr (j, b), p) => Sum.inr (j, b, p)
  left_inv x := by
    rcases x with ⟨j, p⟩ | ⟨j, b, p⟩ <;> rfl
  right_inv x := by
    rcases x with ⟨j, p⟩
    rcases j with j | ⟨j, b⟩ <;> rfl

theorem fold_injective : Function.Injective foldEquiv :=
  foldEquiv.injective

theorem folded_blocks_card : Fintype.card FoldedBlocks = 222 := by
  norm_num [FoldedBlocks]

theorem folded_dimension : Fintype.card NewLabels = 888 := by
  norm_num [NewLabels, FoldedBlocks]

theorem original_dimension : Fintype.card OldLabels = 888 := by
  rw [Fintype.card_congr foldEquiv, folded_dimension]

-- Scalar phase correction on the two sectors, with an invertible map.
theorem phase_negative_branch (z eta : ℂ) (hz : z^4 = -1)
    (he : eta^4 = -1) : (z / eta)^4 = 1 := by
  rw [div_pow, hz, he]
  norm_num

theorem phase_inverse (z eta : ℂ) (he : eta^4 = -1) :
    (z / eta) * eta = z := by
  have h : eta ≠ 0 := by
    intro h0
    rw [h0] at he
    norm_num at he
  exact div_mul_cancel₀ z h

-- 3. Hopf counting formulas from the manuscript; the counting theorem
-- itself (Pick, gcd sum, and exact geometric membership) is a separate task.
def shell (n : ℚ) : ℚ := 4*n^3 + 4*n
def insideCount (n p : ℚ) : ℚ := (8*n^3 - 8*n)/3 + 8*p
def outsideCount (n p : ℚ) : ℚ := (4*n^3 + 20*n)/3 - 8*p

theorem hopf_count_partition (n p : ℚ) :
    insideCount n p + outsideCount n p = shell n := by
  unfold insideCount outsideCount shell
  ring

theorem hopf_count_correction (n p : ℚ) :
    insideCount n p - (2/3)*shell n = 8*p - 16*n/3 := by
  unfold insideCount shell
  ring

theorem hopf_resolution_six :
    shell 6 = 888 ∧ insideCount 6 15 = 680 ∧ outsideCount 6 15 = 208 := by
  norm_num [shell, insideCount, outsideCount]

-- Elementary error estimate using only 0 <= p <= n^2.
-- This suffices for the limiting ratio 2/3 once the counting formula is established.
theorem hopf_error_bound (n p : ℚ) (hn : 1 ≤ n) (hp : 0 ≤ p)
    (hp' : p ≤ n^2) :
    |insideCount n p / shell n - 2/3| ≤ 2/n := by
  have hn0 : 0 < n := by linarith
  have hn2 : 0 ≤ n^2 := sq_nonneg n
  have hs : 0 < shell n := by
    unfold shell
    positivity
  have hdiff : insideCount n p / shell n - 2/3 =
      (8*p - 16*n/3) / shell n := by
    field_simp [ne_of_gt hs]
    unfold insideCount shell
    ring
  rw [hdiff, abs_div, abs_of_pos hs]
  apply (div_le_iff₀ hs).2
  have hb : (2/n)*shell n = 8*n^2 + 8 := by
    unfold shell
    field_simp [ne_of_gt hn0]
    ring
  rw [hb]
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (n-1)]
  · nlinarith

-- Exact area and constant density values for the two flat chart interiors.
-- The square moment, Jacobian, and conformal geometry require separate proofs.
theorem diamond_mass_arithmetic :
    (2 : ℚ) * (1/6) = 1/3 ∧ 2*(2*(1/6) : ℚ) = 2/3 := by
  norm_num

#print axioms edge_code_card
#print axioms square_grid_card
#print axioms representative_card
#print axioms canonicalPair_mem
#print axioms canonicalPair_surj
#print axioms grid_remainder
#print axioms fold_injective
#print axioms folded_blocks_card
#print axioms folded_dimension
#print axioms original_dimension
#print axioms phase_negative_branch
#print axioms phase_inverse
#print axioms hopf_count_partition
#print axioms hopf_count_correction
#print axioms hopf_resolution_six
#print axioms hopf_error_bound
#print axioms diamond_mass_arithmetic

end ROVGRID.GeometryExtension


/- Cubic projection closure.
   Source geometry: cubic-to-hexagonal projection P(x,y,z)=(x-z,y-z),
   as presented in Kehua Atea's "The Cubic Architecture of 37–73".
   Pair counts and polynomial bridge are a separate ROVGRID extension.
   The general algebraic theorem is distinct from the finite counting audit. -/
namespace ROVGRID.CubicProjectionClosure

set_option maxRecDepth 10000
set_option maxHeartbeats 0

noncomputable def collision (n : ℝ) : ℝ := n^2 * (n^2 + 1) / 2
def periodic (n : ℝ) : ℝ := n^5
noncomputable def residual (n : ℝ) : ℝ := periodic n - collision n
noncomputable def halfShell (a : ℝ) : ℝ := ((2*a+1)^4 - (2*a-1)^4)/2
def hexCount (a : ℝ) : ℝ := (a+1)^3-a^3
def starCount (a : ℝ) : ℝ := 2*hexCount a-1

theorem half_shell_expansion (a : ℝ) :
    halfShell a = 32*a^3 + 8*a := by
  unfold halfShell
  ring

theorem bridge_factorization (a : ℝ) :
    2*(residual (a+1)-halfShell a) =
      a*(a-3)*(2*a^3+15*a^2-3*a+4) := by
  unfold residual periodic collision halfShell
  ring

theorem bridge_factor_positive (a : ℝ) (ha : 0 < a) :
    0 < 2*a^3+15*a^2-3*a+4 := by
  have hcube : 0 ≤ 2*a^3 := by positivity
  nlinarith [sq_nonneg (a-1/10)]

theorem bridge_unique_positive (a : ℝ) (ha : 0 < a) :
    residual (a+1) = halfShell a ↔ a = 3 := by
  constructor
  · intro h
    have hf := bridge_factorization a
    rw [h, sub_self, mul_zero] at hf
    have hp := bridge_factor_positive a ha
    rcases mul_eq_zero.mp hf.symm with hz | hz
    · rcases mul_eq_zero.mp hz with hz' | hz'
      · exact (ne_of_gt ha hz').elim
      · linarith
    · exact (ne_of_gt hp hz).elim
  · intro h
    subst a
    norm_num [residual, periodic, collision, halfShell]

theorem cyclotomic_bridge (a : ℝ) :
    (3*a+1)^2+(3*a+1)+1 = 3*hexCount a := by
  unfold hexCount
  ring

theorem collision_star_factor (a : ℝ) :
    2*(collision (a+1)-(a+1)^3-(starCount a-1)) =
      a*(a+1)*(a-3)*(a+4) := by
  unfold collision starCount hexCount
  ring

theorem closure_values :
    hexCount 3 = 37 ∧ starCount 3 = 73 ∧ collision 4 = 136 ∧
    periodic 4 = 1024 ∧ residual 4 = 888 ∧ halfShell 3 = 888 := by
  norm_num [hexCount, starCount, collision, periodic, residual, halfShell]

-- Explicit geometric finite audit, including ordered diagonal/self pairs.
abbrev CubePoint := Fin 4 × Fin 4 × Fin 4
abbrev CubePair := CubePoint × CubePoint

def project (p : CubePoint) : ℤ × ℤ :=
  ((p.1.val : ℤ) - (p.2.2.val : ℤ),
   (p.2.1.val : ℤ) - (p.2.2.val : ℤ))

def exactPairs : Finset CubePair :=
  Finset.univ.filter (fun p => project p.1 = project p.2)

def periodicPairs : Finset CubePair :=
  Finset.univ.filter (fun p => (project p.1).1 % 4 = (project p.2).1 % 4)

theorem exact_subset_periodic : exactPairs ⊆ periodicPairs := by
  intro p hp
  have he : project p.1 = project p.2 := (Finset.mem_filter.mp hp).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he]⟩

-- Native finite evaluation is an additional computational audit;
-- the real polynomial theorems above do not depend on it.
theorem exact_pairs_count : exactPairs.card = 136 := by native_decide
theorem periodic_pairs_count : periodicPairs.card = 1024 := by native_decide
theorem geometric_residual_count : (periodicPairs \ exactPairs).card = 888 := by
  rw [Finset.card_sdiff_of_subset exact_subset_periodic, periodic_pairs_count,
    exact_pairs_count]

#print axioms bridge_factorization
#print axioms bridge_unique_positive
#print axioms closure_values
#print axioms geometric_residual_count

end ROVGRID.CubicProjectionClosure
