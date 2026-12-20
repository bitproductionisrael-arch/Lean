import ROVGRID_GenesisContainerUniqueness
import ROVGRID_GenesisGeometry
import ROVGRID_GenesisDNA

namespace ROVGRID.GenesisIntegral
open ROVGRID.GenesisContainer
open ROVGRID.GenesisGeometry
open ROVGRID.GenesisDNA
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Explicit labels for the six unordered edges of the four-base alphabet.
def edgePair (s : Bool) (k : Fin 3) : Pair :=
  if s then
    if k.val = 0 then (1, 2) else if k.val = 1 then (1, 3) else (2, 3)
  else (0, ⟨k.val + 1, by have h := k.isLt; omega⟩)

def reverseLabel (p : MutationLabel) : MutationLabel :=
  (p.1, p.2.2, p.2.1)

def undirectedMap (x : AxisCross 3) : Option MutationLabel :=
  match x with
  | none => none
  | some (p, s, r) => some (p, edgePair s r)

def directedMap (x : AxisCross 6) : Option MutationLabel :=
  match x with
  | none => none
  | some (p, s, r) =>
    let e := edgePair s ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩
    some (p, if r.val < 3 then e else (e.2, e.1))

def doubleMap (x : AxisCross 12) : Option (Bool × MutationLabel) :=
  match x with
  | none => none
  | some (p, s, r) =>
    (directedMap (some (p, s, ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩))).map
      (fun l => (decide (6 ≤ r.val), l))

-- The following are finite, exhaustive kernel-checked certificates
-- for the specific concrete maps, not just equality of cardinalities.
theorem unordered_injective : Function.Injective undirectedMap := by
  change ∀ x y : AxisCross 3, undirectedMap x = undirectedMap y → x = y
  decide

theorem directed_injective : Function.Injective directedMap := by
  change ∀ x y : AxisCross 6, directedMap x = directedMap y → x = y
  decide

theorem doubled_injective : Function.Injective doubleMap := by
  change ∀ x y : AxisCross 12, doubleMap x = doubleMap y → x = y
  decide

theorem unordered_exact :
    ∀ l : MutationLabel,
      (∃ x : AxisCross 3, undirectedMap x = some l) ↔ l ∈ unorderedLabels := by
  decide

theorem directed_exact :
    ∀ l : MutationLabel,
      (∃ x : AxisCross 6, directedMap x = some l) ↔ l ∈ directedLabels := by
  decide

theorem doubled_exact :
    ∀ b : Bool, ∀ l : MutationLabel,
      (∃ x : AxisCross 12, doubleMap x = some (b, l)) ↔ l ∈ directedLabels := by
  decide

-- The origin maps to the distinguished identity label, none.
theorem identity_maps :
    undirectedMap none = none ∧ directedMap none = none ∧ doubleMap none = none := by
  decide

def orient (b : Bool) (x : AxisCross 3) : AxisCross 6 :=
  match x with
  | none => none
  | some (p, s, r) =>
    some (p, s, if b then ⟨r.val + 3, by have h := r.isLt; omega⟩
                  else ⟨r.val, by have h := r.isLt; omega⟩)

def flipCross (x : AxisCross 6) : AxisCross 6 :=
  match x with
  | none => none
  | some (p, s, r) =>
    some (p, s, if h : r.val < 3 then ⟨r.val + 3, by omega⟩
                  else ⟨r.val - 3, by have hr := r.isLt; omega⟩)

def extend (b : Bool) (x : AxisCross 6) : AxisCross 12 :=
  match x with
  | none => none
  | some (p, s, r) =>
    some (p, s, if b then ⟨r.val + 6, by have h := r.isLt; omega⟩
                  else ⟨r.val, by have h := r.isLt; omega⟩)

theorem orient_preserves_labels :
    ∀ x : AxisCross 3,
      directedMap (orient false x) = undirectedMap x ∧
      directedMap (orient true x) = (undirectedMap x).map reverseLabel := by
  decide

theorem reversal_commutes :
    ∀ x : AxisCross 6,
      directedMap (flipCross x) = (directedMap x).map reverseLabel := by
  decide

theorem reversal_involutive :
    ∀ x : AxisCross 6, flipCross (flipCross x) = x := by
  decide

theorem extension_commutes :
    ∀ b : Bool, ∀ x : AxisCross 6,
      doubleMap (extend b x) = (directedMap x).map (fun l => (b, l)) := by
  decide

-- Star-number formula and explicit standard letter-value transcription.
def star (m : ℕ) : ℕ := 1 + 6*m*(m-1)
def genesisWords : List (List ℕ) :=
  [[2,200,1,300,10,400], [2,200,1], [1,30,5,10,40], [1,400],
   [5,300,40,10,40], [6,1,400], [5,1,200,90]]
def genesisValue : ℕ := (genesisWords.map (fun w => w.sum)).sum

theorem word_values : genesisWords.map (fun w => w.sum) =
    [913,203,86,401,395,407,296] := by decide

theorem star_genesis :
    star 3 = 37 ∧ star 4 = 73 ∧ genesisValue = 2701 ∧
    star 3 * star 4 = genesisValue := by decide

-- The input letter values are explicit data; no physical causal claim.
theorem integral_closure (q : ℚ) (hq : 2 ≤ q) (h : R q = G q) :
    q = 4 ∧
    Fintype.card (AxisCross 3) = 19 ∧
    Fintype.card (AxisCross 6) = 37 ∧
    Fintype.card (AxisCross 12) = 73 ∧
    Fintype.card Word5 - ROVGRID.GeometryExtension.representatives.card = 888 ∧
    Fintype.card (AxisCross 6) * Fintype.card (AxisCross 12) = genesisValue ∧
    (∀ x y : Word4, canonical x = canonical y ↔ x = y ∨ x = rcWord y) ∧
    Function.Injective undirectedMap ∧ Function.Injective directedMap ∧
    Function.Injective doubleMap ∧
    (∀ x : AxisCross 6, directedMap (flipCross x) = (directedMap x).map reverseLabel) ∧
    (∀ b : Bool, ∀ x : AxisCross 6,
      doubleMap (extend b x) = (directedMap x).map (fun l => (b, l))) := by
  have hq4 := (unique_closure q hq).mp h
  have hg : Fintype.card (AxisCross 6) * Fintype.card (AxisCross 12) = genesisValue :=
    genesis_geometry.1.trans star_genesis.2.2.1.symm
  exact ⟨hq4, cross_levels.1, cross_levels.2.1, cross_levels.2.2,
    dna_residual, hg, canonical_complete, unordered_injective, directed_injective,
    doubled_injective, reversal_commutes, extension_commutes⟩

#print axioms unordered_injective
#print axioms directed_injective
#print axioms doubled_injective
#print axioms unordered_exact
#print axioms directed_exact
#print axioms doubled_exact
#print axioms orient_preserves_labels
#print axioms reversal_commutes
#print axioms reversal_involutive
#print axioms extension_commutes
#print axioms word_values
#print axioms star_genesis
#print axioms integral_closure

end ROVGRID.GenesisIntegral
