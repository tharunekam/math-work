import CyclicRimGeometry
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos132.ThirteenRegularExceptions

open Finset
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes key)
open Erdos132.CircleChordProgressions (sq_pos sq_mul full_period punctured_thirteen)
open Erdos132.CyclicRimGeometry (complex complex_injective distance_coordinates measured barycentre equichord_segment)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem different (f : Vertex ↪ Plane) (C : ℂ) {i j : Vertex} (ne : i≠j) :
    complex (f i)-C ≠ complex (f j)-C := by
  intro h
  apply ne
  apply f.injective
  apply complex_injective
  calc
    complex (f i)=(complex (f i)-C)+C := by abel
    _=(complex (f j)-C)+C := congrArg (fun p : ℂ => p+C) h
    _=complex (f j) := by abel

def word151 : ℕ := 30768374290079373291504606938789421191324857571732865452409839526464

def rim151 (k : ℕ) : Vertex :=
  match k%12 with
  | 0 => 0
  | 1 => 8
  | 2 => 11
  | 3 => 3
  | 4 => 2
  | 5 => 7
  | 6 => 10
  | 7 => 6
  | 8 => 1
  | 9 => 4
  | 10 => 12
  | _ => 5

private theorem adjacent151 : ∀ i : Fin 12,
    key word151 (rim151 i.val) (rim151 (i.val+1))=2 := by decide
private theorem separated151 : ∀ i : Fin 11, rim151 i.val≠rim151 (i.val+2) := by decide
private theorem radial151 : ∀ i : Fin 13, key word151 (rim151 i.val) 9=4 := by decide

/-- The indexed physical rim is a single orbit under one primitive circular rotation. -/
theorem orbit151 (f : Vertex ↪ Plane) (v : ℕ→ℝ) (real : Realizes word151 f v) :
    ∃ C z₀ u : ℂ, C=complex (f 9) ∧ z₀≠0 ∧ u^12=1 ∧ (∀ i, 0 < i → i < 12 → u^i≠1) ∧
      ∀ k : Fin 12, complex (f (rim151 k.val))=C+z₀*u^k.val := by
  let C := complex (f 9)
  let z (k : ℕ) := complex (f (rim151 k))-C
  have norms (k : ℕ) (hk : k≤12) : Erdos132.CircleChordProgressions.sq (z k)=v 4 :=
    (distance_coordinates (f (rim151 k)) (f 9)).trans
      ((real (rim151 k) 9).trans (congrArg v (radial151 ⟨k,by omega⟩)))
  have z0 : z 0≠0 := sub_ne_zero.mpr (fun h => (by decide : rim151 0≠9) (f.injective (complex_injective h)))
  have positive : 0<v 4 := (sq_pos z0).trans_eq (norms 0 (by decide))
  have edges (k : ℕ) (hk : k+1≤12) : Erdos132.CircleChordProgressions.sq (z k-z (k+1))=v 2 :=
    (measured f v real C _ _).trans (congrArg v (adjacent151 ⟨k,by omega⟩))
  have back (k : ℕ) (hk : k+2≤12) : z k≠z (k+2) :=
    different f C (separated151 ⟨k,by omega⟩)
  let u := z 1/z 0
  have form : ∀ k≤12, z k=z 0*u^k := equichord_segment z 12 positive norms edges back
  have separate : ∀ k, 0 < k → k < 12 → z k≠z 0 := by
    intro k positive under
    have finite : ∀ i : Fin 12, 0 < i.val → rim151 i.val≠rim151 0 := by decide
    exact different f C (finite ⟨k,under⟩ positive)
  obtain ⟨period,primitive⟩ := full_period (z:=z) (n:=12) (by decide) u z0 form (by rfl) separate
  refine ⟨C,z 0,u,rfl,z0,period,primitive,?_⟩
  intro k
  have value := form k.val (by have := k.isLt; omega)
  change complex (f (rim151 k.val))-C=z 0*u^k.val at value
  calc
    complex (f (rim151 k.val))=C+(complex (f (rim151 k.val))-C) := by abel
    _=C+z 0*u^k.val := congrArg (fun y : ℂ=>C+y) value

def word213 : ℕ := 23607198909705857174842828062252089201730392842455958701232122808579136

def rim213 (k : ℕ) : Vertex :=
  match k%12 with
  | 0 => 5
  | 1 => 6
  | 2 => 10
  | 3 => 7
  | 4 => 4
  | 5 => 11
  | 6 => 8
  | 7 => 3
  | 8 => 1
  | 9 => 0
  | 10 => 2
  | _ => 9

private theorem adjacent213 : ∀ i : Fin 11,
    key word213 (rim213 i.val) (rim213 (i.val+1))=0 := by decide
private theorem separated213 : ∀ i : Fin 10, rim213 i.val≠rim213 (i.val+2) := by decide
private theorem radial213 : ∀ i : Fin 12, key word213 (rim213 i.val) 12=6 := by decide

/-- The indexed physical rim is a single orbit under one primitive circular rotation. -/
theorem orbit213 (f : Vertex ↪ Plane) (v : ℕ→ℝ) (real : Realizes word213 f v) :
    ∃ C z₀ u : ℂ, C=complex (f 12) ∧ z₀≠0 ∧ u^13=1 ∧ u≠1 ∧
      ∀ k : Fin 12, complex (f (rim213 k.val))=C+z₀*u^k.val := by
  let C := complex (f 12)
  let z (k : ℕ) := complex (f (rim213 k))-C
  have norms (k : ℕ) (hk : k≤11) : Erdos132.CircleChordProgressions.sq (z k)=v 6 :=
    (distance_coordinates (f (rim213 k)) (f 12)).trans
      ((real (rim213 k) 12).trans (congrArg v (radial213 ⟨k,by omega⟩)))
  have z0 : z 0≠0 := sub_ne_zero.mpr (fun h => (by decide : rim213 0≠12) (f.injective (complex_injective h)))
  have positive : 0<v 6 := (sq_pos z0).trans_eq (norms 0 (by decide))
  have edges (k : ℕ) (hk : k+1≤11) : Erdos132.CircleChordProgressions.sq (z k-z (k+1))=v 0 :=
    (measured f v real C _ _).trans (congrArg v (adjacent213 ⟨k,by omega⟩))
  have back (k : ℕ) (hk : k+2≤11) : z k≠z (k+2) :=
    different f C (separated213 ⟨k,by omega⟩)
  let u := z 1/z 0
  have form : ∀ k≤11, z k=z 0*u^k := equichord_segment z 11 positive norms edges back
  have nz : u≠0 := by
    apply div_ne_zero _ z0
    exact sub_ne_zero.mpr (fun h => (by decide : rim213 1≠12) (f.injective (complex_injective h)))
  have unit (k : ℕ) (hk : k≤11) : Erdos132.CircleChordProgressions.sq (u^k)=1 := by
    have r := (norms k hk).trans (norms 0 (by decide)).symm
    rw [form k hk,sq_mul] at r
    apply mul_left_cancel₀ (sq_pos z0).ne'
    exact r.trans (mul_one _).symm
  have same : Erdos132.CircleChordProgressions.sq (z 11-z 0)=Erdos132.CircleChordProgressions.sq (z 2-z 0) :=
    (measured f v real C _ _).trans ((congrArg v (by decide :
      key word213 (rim213 11) (rim213 0)=key word213 (rim213 2) (rim213 0))).trans
      (measured f v real C _ _).symm)
  have diff (k : ℕ) (hk : k≤11) : z k-z 0=z 0*(u^k-1) := by rw [form k hk]; ring
  rw [diff 11 (by decide),diff 2 (by decide),sq_mul,sq_mul] at same
  have chord := mul_left_cancel₀ (sq_pos z0).ne' same
  have nine : u^9≠1 := by
    intro pow
    apply different f C (by decide : rim213 9≠rim213 0)
    change z 9=z 0
    rw [form 9 (by decide),pow,mul_one]
  obtain ⟨period,nontrivial⟩ := punctured_thirteen (unit 11 (by decide)) (unit 2 (by decide)) chord nz nine
  refine ⟨C,z 0,u,rfl,z0,period,nontrivial,?_⟩
  intro k
  have value := form k.val (by have := k.isLt; omega)
  change complex (f (rim213 k.val))-C=z 0*u^k.val at value
  calc
    complex (f (rim213 k.val))=C+(complex (f (rim213 k.val))-C) := by abel
    _=C+z 0*u^k.val := congrArg (fun y : ℂ=>C+y) value

def word214 : ℕ := 19278895176082021569528104405243011183490422773500940500673974007575616

def rim214 (k : ℕ) : Vertex :=
  match k%13 with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 8
  | 4 => 12
  | 5 => 4
  | 6 => 7
  | 7 => 11
  | 8 => 6
  | 9 => 5
  | 10 => 10
  | 11 => 9
  | _ => 2

private theorem adjacent214 : ∀ i : Fin 13,
    key word214 (rim214 i.val) (rim214 (i.val+1))=0 := by decide
private theorem separated214 : ∀ i : Fin 12, rim214 i.val≠rim214 (i.val+2) := by decide

private theorem row_mass (v : ℕ→ℝ) (i : Vertex) :
    (∑ j : Vertex, v (key word214 i j))=v 8+2*(v 0+v 1+v 2+v 3+v 4+v 5) := by
  fin_cases i
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 8+(v 0+(v 0+(v 1+(v 2+(v 3+(v 2+(v 4+(v 5+(v 1+(v 5+(v 4+v 3))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 0+(v 8+(v 1+(v 0+(v 3+(v 2+(v 4+(v 2+(v 1+(v 5+(v 3+(v 4+v 5))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 0+(v 1+(v 8+(v 5+(v 4+(v 5+(v 3+(v 4+(v 3+(v 0+(v 1+(v 2+v 2))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 1+(v 0+(v 5+(v 8+(v 5+(v 4+(v 4+(v 3+(v 0+(v 3+(v 2+(v 2+v 1))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 2+(v 3+(v 4+(v 5+(v 8+(v 3+(v 5+(v 0+(v 1+(v 4+(v 2+(v 1+v 0))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 3+(v 2+(v 5+(v 4+(v 3+(v 8+(v 0+(v 5+(v 4+(v 1+(v 0+(v 1+v 2))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 2+(v 4+(v 3+(v 4+(v 5+(v 0+(v 8+(v 1+(v 2+(v 5+(v 1+(v 0+v 3))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 4+(v 2+(v 4+(v 3+(v 0+(v 5+(v 1+(v 8+(v 5+(v 2+(v 3+(v 0+v 1))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 5+(v 1+(v 3+(v 0+(v 1+(v 4+(v 2+(v 5+(v 8+(v 2+(v 4+(v 3+v 0))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 1+(v 5+(v 0+(v 3+(v 4+(v 1+(v 5+(v 2+(v 2+(v 8+(v 0+(v 3+v 4))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 5+(v 3+(v 1+(v 2+(v 2+(v 0+(v 1+(v 3+(v 4+(v 0+(v 8+(v 5+v 4))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 4+(v 4+(v 2+(v 2+(v 1+(v 1+(v 0+(v 0+(v 3+(v 3+(v 5+(v 8+v 5))))))))))))=_
    ring
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (v 3+(v 5+(v 2+(v 1+(v 0+(v 2+(v 3+(v 1+(v 0+(v 4+(v 4+(v 5+v 8))))))))))))=_
    ring

/-- The indexed physical rim is a single orbit under one primitive circular rotation. -/
theorem orbit214 (f : Vertex ↪ Plane) (v : ℕ→ℝ) (real : Realizes word214 f v) :
    ∃ C z₀ u : ℂ, z₀≠0 ∧ u^13=1 ∧ (∀ i, 0 < i → i < 13 → u^i≠1) ∧
      ∀ k : Fin 13, complex (f (rim214 k.val))=C+z₀*u^k.val := by
  let coordinates : Vertex ↪ ℂ := ⟨fun i=>complex (f i),fun _ _ h=>f.injective (complex_injective h)⟩
  have mass (i : Vertex) : (∑ j : Vertex, Erdos132.CircleChordProgressions.sq (coordinates i-coordinates j))=
      v 8+2*(v 0+v 1+v 2+v 3+v 4+v 5) := by
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) (row_mass v i)
    exact (distance_coordinates (f i) (f j)).trans (real i j)
  obtain ⟨C,R,positive,radial⟩ := barycentre coordinates _ mass
  let z (k : ℕ) := complex (f (rim214 k))-C
  have norms (k : ℕ) (_ : k≤13) : Erdos132.CircleChordProgressions.sq (z k)=R := radial (rim214 k)
  have edges (k : ℕ) (hk : k+1≤13) : Erdos132.CircleChordProgressions.sq (z k-z (k+1))=v 0 :=
    (measured f v real C _ _).trans (congrArg v (adjacent214 ⟨k,by omega⟩))
  have back (k : ℕ) (hk : k+2≤13) : z k≠z (k+2) :=
    different f C (separated214 ⟨k,by omega⟩)
  let u := z 1/z 0
  have form : ∀ k≤13, z k=z 0*u^k := equichord_segment z 13 positive norms edges back
  have z0 : z 0≠0 := by
    intro zero
    have q := norms 0 (by decide)
    rw [zero] at q
    simp [Erdos132.CircleChordProgressions.sq] at q
    linarith
  have separate : ∀ k, 0 < k → k < 13 → z k≠z 0 := by
    intro k positive under
    have finite : ∀ i : Fin 13, 0 < i.val → rim214 i.val≠rim214 0 := by decide
    exact different f C (finite ⟨k,under⟩ positive)
  obtain ⟨period,primitive⟩ := full_period (z:=z) (n:=13) (by decide) u z0 form (by rfl) separate
  refine ⟨C,z 0,u,z0,period,primitive,?_⟩
  intro k
  have value := form k.val (by have := k.isLt; omega)
  change complex (f (rim214 k.val))-C=z 0*u^k.val at value
  calc
    complex (f (rim214 k.val))=C+(complex (f (rim214 k.val))-C) := by abel
    _=C+z 0*u^k.val := congrArg (fun y : ℂ=>C+y) value

end Erdos132.ThirteenRegularExceptions
#print axioms Erdos132.ThirteenRegularExceptions.orbit151
#print axioms Erdos132.ThirteenRegularExceptions.orbit213
#print axioms Erdos132.ThirteenRegularExceptions.orbit214
