prelude
import RamseySlicedDensity
import RamseyAnchoredCliques

namespace Erdos77Face

open Erdos77Binary (Cube total total_mono)
open Erdos77BinarySwitch (sum_scale)
open Erdos77CycleGap (bit)
open Erdos77CubeWalk (distance)
open Erdos77Harris (population holds population_nonnegative)
open Erdos77Anchor (sum_exchange sum_at_le marked)
open Erdos77ExtensionRows (Mask Table wordRow ofRow entries_ofRow size size_congr Monochrome Avoid Has
  admissible extend critical_pair critical_distance word_distance)

private theorem bit_nonnegative (v : Bool) : 0≤bit v := by cases v <;> decide

private theorem weighted_cover (n : Nat) (F R : Cube n → Bool) (cell : Cube n → Cube n → Bool)
    (q a : Int) (q0 : 0≤q)
    (cover : ∀x,F x=true → ∃u,R u=true ∧ cell u x=true)
    (slice : ∀u,R u=true → q*population n (fun x => cell u x && F x)≤a) :
    q*population n F≤a*population n R := by
  let f (u x : Cube n) := bit (R u)*bit (cell u x && F x)
  have nz (u x : Cube n) : 0≤f u x := Int.mul_nonneg (bit_nonnegative _) (bit_nonnegative _)
  have each (x : Cube n) : bit (F x)≤total n (fun u => f u x) := by
    cases good : F x with
    | false =>
      have bound:=total_mono n (fun u => nz u x)
      have zero:=sum_scale n 0 (fun _ => 1)
      have z : total n (fun _ => (0:Int))=0 := by simpa using zero
      change 0≤total n (fun u => f u x)
      simpa only [z] using bound
    | true =>
      obtain ⟨u,ru,hit⟩:=cover x good
      have h:=sum_at_le n (fun u => f u x) (fun u => nz u x) u
      have one : f u x=1 := by simp [f,ru,hit,good,bit]
      rw [one] at h
      exact h
  have perLabel (u : Cube n) : q*total n (f u)≤a*bit (R u) := by
    change q*total n (fun x => bit (R u)*bit (cell u x && F x))≤_
    rw [sum_scale]
    cases e : R u with
    | false => simp [bit]
    | true => simpa [bit,population] using slice u e
  have combined:=Int.mul_le_mul_of_nonneg_left (total_mono n each) q0
  rw [sum_exchange n n (fun x u => f u x)] at combined
  have bound:=total_mono n perLabel
  rw [sum_scale n q (fun u => total n (f u)),sum_scale n a (fun u => bit (R u))] at bound
  exact Int.le_trans combined bound

private theorem anchored_witness (n r : Nat) (s a : Mask) (g : Table) (c : Bool) (x : Cube n)
    (sz : size n s=r) (mono : Monochrome n g c s)
    (inside : ∀i,i<n → s i=true → a i=c ∧ wordRow n x i=c) :
    ∃u,marked n r g c a u=true ∧ fixedCell n (wordRow n u) c x=true := by
  let u:=ofRow n s
  have eq (i : Nat) (hi : i<n) : wordRow n u i=s i := entries_ofRow n s i hi
  refine ⟨u,(holds _).mpr ⟨(size_congr eq).trans sz,?_,?_⟩,?_⟩
  · intro i hi j hj si sj
    exact mono i hi j hj (eq i hi ▸ si) (eq j (by omega) ▸ sj)
  · intro i hi si
    exact (inside i hi (eq i hi ▸ si)).1
  · exact fixedCell_of n _ c x (fun i hi si => (inside i hi (eq i hi ▸ si)).2)

private theorem in_avoider (n r b : Nat) (g : Table) (x : Cube n) (h : admissible n r b g x=true) :
    Avoid (n+1) (extend g n (wordRow n x)) (r+2) (b+2) := by
  unfold admissible at h
  split at h
  · assumption
  · contradiction

/-- A red (or blue) clique of an admissible anchor fixes coordinates of
every feasible word that uses it. Inside that face the unused opposite
clique still gives a strict diameter deficit. The two bounds apply
separately even if the opposite color has many clique witnesses. -/
theorem anchored_sliced_census (n r b : Nat) (g : Table) (a : Mask) (rp : 0<r) (bp : 0<b)
    (ok : Avoid (n+1) (extend g n a) (r+2) (b+2))
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2)) :
    (((n-r)+(n-r):Nat):Int)*population n (admissible n r b g)≤
      ((((n-r:Nat):Int)+1-b)*(2:Int)^(n-r))*population n (marked n r g true a) ∧
    (((n-b)+(n-b):Nat):Int)*population n (admissible n r b g)≤
      ((((n-b:Nat):Int)+1-r)*(2:Int)^(n-b))*population n (marked n b g false a) := by
  have fit:=critical_distance n r b g a a threshold ok ok
  have pair (x y : Cube n) (gx : admissible n r b g x=true) (gy : admissible n r b g y=true) :
      distance n x y+r+b≤n := by
    have h:=critical_distance n r b g _ _ threshold (in_avoider n r b g x gx) (in_avoider n r b g y gy)
    simpa only [word_distance] using h
  constructor
  · apply weighted_cover n _ _ (fun u => fixedCell n (wordRow n u) true) _ _ (by omega)
    · intro x hx
      obtain ⟨s,sz,mono,both⟩:=(critical_pair n r b g a _ threshold ok (in_avoider n r b g x hx)).1
      exact anchored_witness n r s a g true x sz mono both
    · intro u ru
      exact sliced_density n r b _ true _ ((holds _).mp ru).1 bp (by omega) pair
  · apply weighted_cover n _ _ (fun u => fixedCell n (wordRow n u) false) _ _ (by omega)
    · intro x hx
      obtain ⟨s,sz,mono,both⟩:=(critical_pair n r b g a _ threshold ok (in_avoider n r b g x hx)).2
      exact anchored_witness n b s a g false x sz mono both
    · intro u bu
      exact sliced_density n b r _ false _ ((holds _).mp bu).1 rp (by omega)
        (fun x y gx gy => by have h:=pair x y gx gy; omega)

end Erdos77Face

#print axioms Erdos77Face.anchored_sliced_census
