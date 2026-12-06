import AnchorRadius
import H1Bridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace VegaCycleBalls
open W113Vega13
abbrev V := Fin 13
set_option maxRecDepth 120000
set_option maxHeartbeats 0

inductive Family where
  | two | one | three
deriving DecidableEq, Repr
structure Constants where
  pn : Nat
  pd : Nat
  denom : Nat
  high : Nat
  low : Nat
  rn : Nat
  rd : Nat
  optNum : Nat
  optDen : Nat

def constants : Family → Constants
  | .two => ⟨26,41,82,10,4,32,1025,1,82⟩
  | .one => ⟨143,248,248,32,11,121,6200,15,992⟩
  | .three => ⟨13,28,28,4,1,31,700,1,112⟩

structure Entry where
  support : Nat
  family : Family
  full : Nat
  pivot : Nat
  residual : Nat

/-- The index is ascending by the original thirteen-bit support mask. -/
def entry (k : Fin 66) : Entry :=
  match k.val with
  | 0 => ⟨31,.three,7596,1,0⟩
  | 1 => ⟨55,.three,7875,2,0⟩
  | 2 => ⟨94,.three,7596,1,0⟩
  | 3 => ⟨118,.one,7310,0,5⟩
  | 4 => ⟨218,.two,5767,3,1⟩
  | 5 => ⟨242,.two,5767,3,1⟩
  | 6 => ⟨279,.three,7875,2,0⟩
  | 7 => ⟨405,.two,5294,0,1⟩
  | 8 => ⟨453,.two,5294,0,1⟩
  | 9 => ⟨457,.two,3388,6,1⟩
  | 10 => ⟨458,.two,5767,3,1⟩
  | 11 => ⟨481,.two,3667,7,1⟩
  | 12 => ⟨482,.two,5767,3,1⟩
  | 13 => ⟨542,.three,7596,1,0⟩
  | 14 => ⟨790,.one,7310,0,5⟩
  | 15 => ⟨916,.two,5294,0,1⟩
  | 16 => ⟨964,.two,5294,0,1⟩
  | 17 => ⟨968,.two,3388,6,1⟩
  | 18 => ⟨1077,.two,3470,0,1⟩
  | 19 => ⟨1140,.two,3470,0,1⟩
  | 20 => ⟨1264,.one,4780,4,16⟩
  | 21 => ⟨1562,.two,3271,3,1⟩
  | 22 => ⟨1573,.two,3470,0,1⟩
  | 23 => ⟨1577,.two,4819,5,1⟩
  | 24 => ⟨1578,.two,3271,3,1⟩
  | 25 => ⟨1636,.two,3470,0,1⟩
  | 26 => ⟨1640,.two,4540,9,1⟩
  | 27 => ⟨1810,.two,3271,3,1⟩
  | 28 => ⟨1825,.two,4819,5,1⟩
  | 29 => ⟨1826,.two,3271,3,1⟩
  | 30 => ⟨1936,.one,4771,4,16⟩
  | 31 => ⟨2226,.two,5767,3,1⟩
  | 32 => ⟨2465,.two,3420,0,1⟩
  | 33 => ⟨2466,.two,3420,0,1⟩
  | 34 => ⟨2597,.two,4819,5,1⟩
  | 35 => ⟨2601,.two,4819,5,1⟩
  | 36 => ⟨2602,.two,4540,9,1⟩
  | 37 => ⟨2660,.two,3411,2,1⟩
  | 38 => ⟨2664,.two,3411,2,1⟩
  | 39 => ⟨2708,.two,5294,0,1⟩
  | 40 => ⟨2756,.two,5294,0,1⟩
  | 41 => ⟨2760,.two,3411,2,1⟩
  | 42 => ⟨2849,.two,3420,0,1⟩
  | 43 => ⟨2850,.two,3420,0,1⟩
  | 44 => ⟨3248,.three,3407,4,0⟩
  | 45 => ⟨3728,.three,3407,4,0⟩
  | 46 => ⟨4421,.two,3667,7,1⟩
  | 47 => ⟨4425,.two,3388,6,1⟩
  | 48 => ⟨4426,.two,3388,6,1⟩
  | 49 => ⟨4449,.two,4796,0,1⟩
  | 50 => ⟨4450,.two,4796,0,1⟩
  | 51 => ⟨4932,.two,4787,2,1⟩
  | 52 => ⟨4936,.two,4787,2,1⟩
  | 53 => ⟨5204,.two,3470,0,1⟩
  | 54 => ⟨5328,.three,4783,4,0⟩
  | 55 => ⟨5394,.two,3271,3,1⟩
  | 56 => ⟨5409,.two,4796,0,1⟩
  | 57 => ⟨5410,.two,4796,0,1⟩
  | 58 => ⟨5520,.three,4783,4,0⟩
  | 59 => ⟨5700,.two,3470,0,1⟩
  | 60 => ⟨5704,.two,4787,2,1⟩
  | 61 => ⟨6433,.two,4796,0,1⟩
  | 62 => ⟨6434,.two,4796,0,1⟩
  | 63 => ⟨6724,.two,4787,2,1⟩
  | 64 => ⟨6728,.two,4787,2,1⟩
  | 65 => ⟨7312,.three,4783,4,0⟩
  | _ => ⟨31,.three,7596,1,0⟩

def cfg (e : Entry) := constants e.family
def capN (e : Entry) (i : V) : ℕ := if e.support.testBit i.val then (cfg e).high else (cfg e).low
def halfN (e : Entry) (i : V) : ℕ :=
  if e.full.testBit i.val then capN e i else if i.val = e.pivot then e.residual else 0
def natEnergy (x : V → ℕ) : ℕ :=
  ∑ i, ∑ j, if FlatVega.graph i j then x i * x j else 0
noncomputable def scaled (d : ℕ) (x : V → ℕ) (i : V) : ℝ := (x i : ℝ) / (d : ℝ)
noncomputable def center (e : Entry) : V → ℝ := scaled (cfg e).denom (capN e)
noncomputable def half (e : Entry) : V → ℝ := scaled (cfg e).denom (halfN e)
noncomputable def parameter (e : Entry) : ℝ := ((cfg e).pn : ℝ) / (cfg e).pd
noncomputable def radius (e : Entry) : ℝ := ((cfg e).rn : ℝ) / (cfg e).rd
noncomputable def originalCenter (k : Fin 66) (v : W113Vega13.Vertex) : ℝ :=
  center (entry k) (FlatVega.flatten v)

theorem center_is_ray (e : Entry) (i : V) : center e i =
    (1 - parameter e) * (if e.support.testBit i.val then (1/5 : ℝ) else 0) +
    parameter e * (1/13 : ℝ) := by
  cases e with
  | mk m f full pivot rest =>
    cases f <;> cases h : m.testBit i.val <;>
      norm_num [center,scaled,capN,parameter,cfg,constants,h]

def Valid (e : Entry) : Prop :=
  0 < (cfg e).denom ∧ 0 < (cfg e).rd ∧
  (∀ i, halfN e i ≤ capN e i) ∧
  (∑ i, capN e i) = (cfg e).denom ∧ 2*(∑ i,halfN e i) = (cfg e).denom ∧
  natEnergy (halfN e) * (cfg e).optDen = 2*(cfg e).optNum*(cfg e).denom^2 ∧
  50*(cfg e).rd*natEnergy (halfN e) + 25*(cfg e).rn*(cfg e).denom^2 =
    2*(cfg e).rd*(cfg e).denom^2

instance (e : Entry) : Decidable (Valid e) := by unfold Valid; infer_instance

/-- The kernel checks all half capacities, both masses, the exact ordered graph costs,
and the exact slack-radius identity against the registered adjacency relation. -/
theorem entries_valid : ∀ k : Fin 66, Valid (entry k) := by decide +kernel

def inducedPentagon (m : Nat) : Prop :=
  (∑ i : V, if m.testBit i.val then (1 : ℕ) else 0) = 5 ∧
  ∀ i : V, m.testBit i.val = true →
    (∑ j : V, if m.testBit j.val && decide (FlatVega.graph i j) then (1 : ℕ) else 0) = 2
instance (m : Nat) : Decidable (inducedPentagon m) := by unfold inducedPentagon; infer_instance

theorem all_pentagons : ∀ k : Fin 66, inducedPentagon (entry k).support := by decide +kernel
theorem supports_distinct : ∀ k j : Fin 66, (entry k).support = (entry j).support → k = j := by
  decide +kernel
theorem family_counts :
    (Finset.univ.filter (fun k : Fin 66 => (entry k).family = .two)).card = 52 ∧
    (Finset.univ.filter (fun k : Fin 66 => (entry k).family = .one)).card = 4 ∧
    (Finset.univ.filter (fun k : Fin 66 => (entry k).family = .three)).card = 10 := by
  decide +kernel

private theorem scaled_mass (d : ℕ) (x : V → ℕ) :
    (∑ i, scaled d x i) = ((∑ i, x i : ℕ) : ℝ) / (d : ℝ) := by
  simp only [scaled,Nat.cast_sum,Finset.sum_div]

private theorem nat_energy_cast (x : V → ℕ) :
    (natEnergy x : ℝ) = AffineSelectors.energy FlatVega.graph (fun i => (x i : ℝ)) := by
  unfold natEnergy AffineSelectors.energy
  simp only [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : FlatVega.graph i j <;> simp [h]

private theorem scaled_energy (d : ℕ) (x : V → ℕ) :
    VegaTransport.form FlatVega.graph (scaled d x) (scaled d x) =
      (natEnergy x : ℝ)/(d:ℝ)^2 := by
  change AffineSelectors.energy FlatVega.graph (fun i => (x i : ℝ)/(d:ℝ)) = _
  rw [AffineSelectors.energy_div, nat_energy_cast]

/-- Any normalized nonnegative capacity in a listed closed L1 ball admits a sparse half.
This conclusion concerns the original finite-sum graph, for all 66 centers at once. -/
theorem all_original_balls (k : Fin 66) (w : W113Vega13.Vertex → ℝ)
    (w0 : ∀ v, 0 ≤ w v) (w1 : (∑ v,w v) = 1)
    (hdist : (∑ v, |originalCenter k v - w v|) ≤ radius (entry k)) :
    W113Vega13.SparseHalf w := by
  let e := entry k
  obtain ⟨hd,hr,hcap,hcm,hhm,_hexact,hmargin⟩ := entries_valid k
  have D : (0:ℝ) < (cfg e).denom := by exact_mod_cast hd
  have R : (0:ℝ) < (cfg e).rd := by exact_mod_cast hr
  have cMass : (∑ i, center e i) = 1 := by
    change (∑ i, scaled (cfg e).denom (capN e) i) = 1
    rw [scaled_mass, show (∑ i, capN e i) = (cfg e).denom from hcm, div_self D.ne']
  have hMass : (∑ i, half e i) = 1/2 := by
    have eq : (2:ℝ) * ((∑ i, halfN e i : ℕ) : ℝ) = ((cfg e).denom : ℝ) := by exact_mod_cast hhm
    change (∑ i, scaled (cfg e).denom (halfN e) i) = 1/2
    rw [scaled_mass, div_eq_iff D.ne']
    linarith
  have feasible (i : V) : 0 ≤ half e i ∧ half e i ≤ center e i := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) D.le,div_le_div_of_nonneg_right ?_ D.le⟩
    exact_mod_cast hcap i
  have gap : VegaTransport.form FlatVega.graph (half e) (half e) + radius e / 2 = 1/25 := by
    have hm : (50:ℝ)*(cfg e).rd*(natEnergy (halfN e):ℝ) +
        25*(cfg e).rn*((cfg e).denom:ℝ)^2 = 2*(cfg e).rd*((cfg e).denom:ℝ)^2 := by
      exact_mod_cast hmargin
    unfold half radius
    rw [scaled_energy]
    field_simp [D.ne', R.ne'] <;> nlinarith only [hm]
  let v := FlatVega.weights w
  have vm : (∑ i, v i) = 1 := (FlatVega.flatten.symm.sum_comp w).trans w1
  have vd : (∑ i, |center e i - v i|) ≤ radius e := by
    have dist := (FlatVega.flatten.symm.sum_comp (fun z => |originalCenter k z - w z|)).le.trans hdist
    simpa only [originalCenter,Equiv.apply_symm_apply,v,FlatVega.weights,e] using dist
  obtain ⟨s,hfit,hsum,hq⟩ := VegaTransport.transfer FlatVega.graph (half e) v
    (fun i => (feasible i).1) (fun i => w0 _) hMass vm
  have loss := VegaTransport.deficit_le_half_l1 (center e) v (half e) (fun i => (feasible i).2) cMass vm
  apply FlatVega.sparse_half_of_flat
  refine ⟨s,hfit,hsum,?_⟩
  change 25 * VegaTransport.form FlatVega.graph s s ≤ 1
  linarith only [hq,loss,vd,gap]

end VegaCycleBalls
#print axioms VegaCycleBalls.entries_valid
#print axioms VegaCycleBalls.all_pentagons
#print axioms VegaCycleBalls.supports_distinct
#print axioms VegaCycleBalls.family_counts
#print axioms VegaCycleBalls.all_original_balls
