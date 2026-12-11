import Mathlib
import ROVGRID_Hopf160Concrete
import ROVGRID_MinimalKernel

namespace ROVGRID.HopfEnumeration
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev V := Int × Int × Int × Int
abbrev Key := Int × Int × Int

-- The radius and ambient dimension are the declared minimal-kernel generators.
def radius : Nat := ROVGRID.MinimalKernel.arity
def coords : List Int :=
  (List.range (2*radius+1)).map (fun n => (n : Int)-(radius : Int))
def cube : List V :=
  coords.flatMap fun a => coords.flatMap fun b =>
    coords.flatMap fun c => coords.map fun d => (a,b,c,d)
def boundary (v : V) : Bool :=
  let (a,b,c,d) := v
  decide (max (max a.natAbs b.natAbs) (max c.natAbs d.natAbs) = radius)
def positive (v : V) : Bool :=
  let (a,b,c,d) := v
  if a != 0 then decide (0 < a)
  else if b != 0 then decide (0 < b)
  else if c != 0 then decide (0 < c)
  else decide (0 < d)
def B3 : List V := cube.filter boundary
def X : List V := B3.filter positive

-- Reduced Gaussian rational coordinate (c+di)/(a+bi).
-- Infinity is represented by (0,0,0). No antipodal quotient on the base.
def key (v : V) : Key :=
  let (a,b,c,d) := v
  let u := a*a+b*b
  let x := a*c+b*d
  let y := a*d-b*c
  if u = 0 then (0,0,0)
  else
    let g : Int := Int.ofNat (Nat.gcd (Nat.gcd x.natAbs y.natAbs) u.natAbs)
    (x/g,y/g,u/g)

def keyLE (p q : Key) : Bool :=
  decide (p.1 < q.1 ∨ (p.1 = q.1 ∧
    (p.2.1 < q.2.1 ∨ (p.2.1 = q.2.1 ∧ p.2.2 ≤ q.2.2))))

def rotate (v : V) : V :=
  let (a,b,c,d) := v
  (a,b,-d,c)
def conjugate (v : V) : V :=
  let (a,b,c,d) := v
  (a,-b,c,-d)
def swap (v : V) : V :=
  let (a,b,c,d) := v
  (c,d,a,b)
def rotations (v : V) : List V :=
  [v, rotate v, rotate (rotate v), rotate (rotate (rotate v))]
def images (v : V) : List Key :=
  ([v, conjugate v, swap v, conjugate (swap v)].flatMap rotations).map key
def orbitKey (v : V) : Key :=
  (images v).foldl (fun a b => if keyLE a b then a else b) (key v)

-- Group consecutive equal keys after sorting; no target multiplicities supplied.
def groupAux {α β : Type} [BEq β] (f : α → β) :
    List α → List α → List (List α) → List (List α)
  | [], cur, acc => (if cur.isEmpty then acc else cur.reverse :: acc).reverse
  | x::xs, [], acc => groupAux f xs [x] acc
  | x::xs, y::ys, acc =>
      if f x == f y then groupAux f xs (x::y::ys) acc
      else groupAux f xs [x] ((y::ys).reverse::acc)

def fibers : List (List V) :=
  groupAux key (X.mergeSort (fun a b => keyLE (key a) (key b))) [] []
def multCount (m : Nat) : Nat :=
  (fibers.filter (fun f => f.length == m)).length
def sector : List (List V) :=
  fibers.filter (fun f => f.length == ROVGRID.MinimalKernel.dimension)
def orbitOfFiber (f : List V) : Key := orbitKey f.head!
def orbitGroups : List (List (List V)) :=
  (groupAux orbitOfFiber
    (sector.mergeSort (fun f g => keyLE (orbitOfFiber f) (orbitOfFiber g))) [] [])
    |>.mergeSort (fun f g => decide (f.length ≤ g.length))
def orderedFibers : List (List V) := orbitGroups.flatten
def rows : List V := orderedFibers.flatten

theorem shell_size : B3.length = 1776 := by decide +kernel
theorem projective_size : X.length = 888 := by decide +kernel
theorem base_size : fibers.length = 358 := by decide +kernel
theorem multiplicity_histogram :
    multCount 2 = 304 ∧ multCount 4 = 40 ∧
    multCount 6 = 8 ∧ multCount 12 = 6 := by decide +kernel
theorem fiber_sizes_complete :
    fibers.all (fun f => [2,4,6,12].contains f.length) = true := by decide +kernel
theorem sector_size : sector.length = 40 := by decide +kernel
theorem orbit_sizes : orbitGroups.map List.length = [8,8,8,16] := by decide +kernel
theorem row_count : rows.length = 160 := by decide +kernel

-- Check the 16 generated images preserve the sector, and that their
-- computed canonical representative agrees throughout each orbit.
def sectorKeys : List Key := sector.map (fun f => key f.head!)
def orbitKeys : List Key :=
  orbitGroups.map (fun g => orbitOfFiber g.head!)
theorem orbit_action_certificate :
    sector.all (fun f =>
      let v := f.head!
      (images v).all (fun k => sectorKeys.contains k) &&
      (images v).eraseDups.length ==
        (sector.filter (fun g => orbitOfFiber g == orbitOfFiber f)).length) = true := by
  decide +kernel

-- Compare the actual coordinate-induced labels with the labels of the
-- already-verified concrete rational matrices after deterministic ordering.
def rowAt (i : Fin 160) : V := rows[i.val]'(by rw [row_count]; exact i.isLt)
def fiberKeys : List Key := orderedFibers.map (fun f => key f.head!)
def geometricFiber (i : Fin 160) : Nat := fiberKeys.idxOf (key (rowAt i))
def geometricOrbit (i : Fin 160) : Nat := orbitKeys.idxOf (orbitKey (rowAt i))

theorem labels_agree :
    ∀ i : Fin 160, geometricFiber i = ROVGRID.Hopf160Concrete.fiber i ∧
      geometricOrbit i = ROVGRID.Hopf160Concrete.orbit i := by
  decide +kernel

def geometricF : Matrix (Fin 160) (Fin 160) ℚ :=
  ROVGRID.Hopf160Concrete.avg geometricFiber
def geometricG : Matrix (Fin 160) (Fin 160) ℚ :=
  ROVGRID.Hopf160Concrete.avg geometricOrbit
def geometricJ : Matrix (Fin 160) (Fin 160) ℚ :=
  ROVGRID.Hopf160Concrete.J

theorem F_bridge : geometricF = ROVGRID.Hopf160Concrete.F := by
  have h : geometricFiber = ROVGRID.Hopf160Concrete.fiber :=
    funext (fun i => (labels_agree i).1)
  unfold geometricF ROVGRID.Hopf160Concrete.F
  rw [h]

theorem G_bridge : geometricG = ROVGRID.Hopf160Concrete.G := by
  have h : geometricOrbit = ROVGRID.Hopf160Concrete.orbit :=
    funext (fun i => (labels_agree i).2)
  unfold geometricG ROVGRID.Hopf160Concrete.G
  rw [h]

theorem geometric_ranks :
    geometricF.rank = 40 ∧ geometricG.rank = 4 ∧ geometricJ.rank = 1 ∧
    (geometricF-geometricG).rank = 36 ∧
    (geometricF-geometricG+geometricJ).rank = 37 := by
  rw [F_bridge, G_bridge]
  exact ROVGRID.Hopf160Concrete.concrete_ranks

#print axioms projective_size
#print axioms multiplicity_histogram
#print axioms orbit_sizes
#print axioms orbit_action_certificate
#print axioms labels_agree
#print axioms F_bridge
#print axioms G_bridge
#print axioms geometric_ranks

end ROVGRID.HopfEnumeration
