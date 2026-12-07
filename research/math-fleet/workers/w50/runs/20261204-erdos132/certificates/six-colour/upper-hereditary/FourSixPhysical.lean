import FourSixCharts
import SixPaletteCompletion
import Mathlib.Tactic.NormNum

namespace Erdos132.FourSixClassification
open Erdos132.PhysicalPrimaryCatalogue (Covers embedding_of_equalities)
open Erdos132.PatternRestriction (Colouring Realizable label)
open Erdos132.PlanarGram (Plane sqDist sqDist_pos gram_eq_zero gramPolynomial)
open Erdos132.ReflectedPattern (colour)

private def edges (d : Colouring 4 6) :=
  [d 0 1,d 0 2,d 0 3,d 1 2,d 1 3,d 2 3]

private theorem edge_at (d : Colouring 4 6) (i j : Fin 4) (h : i≠j) :
    (edges d)[slot i j]?=some (label d i j) := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim

private theorem at_name {α : Type*} (r : List Nat) (xs names : List α)
    (mapped : r.map (fun i=>names[i]?)=xs.map some) (i : ℕ) (x : α) (hit : xs[i]?=some x) :
    names[r.getD i 0]?=some x := by
  have point := congrArg (fun ys : List (Option α)=>ys[i]?) mapped
  change (r.map (fun i=>names[i]?))[i]?=(xs.map some)[i]? at point
  rw [List.getElem?_map,List.getElem?_map,hit] at point
  cases eq : r[i]? with
  | none => simp [eq] at point
  | some c => simpa [List.getD_eq_getElem?_getD,eq] using point

private theorem same_iff {α : Type*} (names : List α) (nd : names.Nodup)
    {i j : ℕ} {a b : α} (ha : names[i]?=some a) (hb : names[j]?=some b) :
    a=b ↔ i=j := by
  obtain ⟨il,fa⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨jl,fb⟩ := List.getElem?_eq_some_iff.mp hb
  rw [←fa,←fb]
  exact nd.getElem_inj_iff

private theorem not_one (d : Colouring 4 6) (physical : Realizable d)
    (same : ∀ i j : Fin 4, i<j → label d i j=label d 0 1) : False := by
  obtain ⟨p,x,inj,_,edges⟩ := physical
  let t := x (label d 0 1)
  have hit (i j : Fin 4) (lt : i<j) : sqDist (p i) (p j)=t := by
    have h := same i j lt
    rw [label,min_eq_left lt.le,max_eq_right lt.le] at h
    exact (edges i j lt).trans (congrArg x h)
  have bound := sqDist_pos (inj.ne (by decide : (0 : Fin 4)≠1))
  have pos : 0<t := hit 0 1 (by decide) ▸ bound
  have gram := gram_eq_zero (p 0) (p 1) (p 2) (p 3)
  rw [hit 0 1 (by decide),hit 0 2 (by decide),hit 0 3 (by decide),
    hit 1 2 (by decide),hit 1 3 (by decide),hit 2 3 (by decide)] at gram
  have determinant : gramPolynomial t t t t t t=4*t^3 := by unfold gramPolynomial; ring
  rw [determinant] at gram
  exact (mul_ne_zero (by norm_num : (4:ℝ)≠0) (pow_ne_zero 3 pos.ne')) gram

/-- Complete base of the six-hue physical induction. The only one of the 25
four-site equality partitions up to site permutation excluded here would
require four equidistant distinct sites in the Euclidean plane. -/
theorem physical : Covers 4 6 keys := by
  intro d live
  obtain ⟨r,member,names,nd,mapped⟩ := Erdos132.RestrictedGrowth.normalize (edges d)
  have observed (i j : Fin 4) (diff : i≠j) :
      names[r.getD (slot i j) 0]?=some (label d i j) :=
    at_name r (edges d) names mapped _ _ (edge_at d i j diff)
  have avail := List.all_eq_true.mp exhaust r member
  rcases Bool.or_eq_true_iff.mp avail with mono|someChart
  · have raw : r=[0,0,0,0,0,0] := by simpa using mono
    subst r
    have zero (i j : Fin 4) : ([0,0,0,0,0,0] : List ℕ).getD (slot i j) 0=0 := by
      fin_cases i <;> fin_cases j <;> rfl
    exfalso
    apply not_one d live
    intro i j lt
    apply (same_iff names nd (observed i j lt.ne) (observed 0 1 (by decide))).mpr
    rw [zero,zero]
  · obtain ⟨c,mem,corr⟩ := List.any_eq_true.mp someChart
    have eq : c.raw=r := by simpa using corr
    obtain ⟨known,inj,used,isom⟩ := of_decide_eq_true (List.all_eq_true.mp all_charts c mem)
    refine ⟨(c.palette,c.word),known,⟨Nat.succ_ne_zero _⟩,?_⟩
    apply embedding_of_equalities _ d ⟨c.site,inj⟩
    · intro h
      obtain ⟨i,j,lt,same⟩ := used h
      exact ⟨i,j,lt.ne,by simpa only [label,min_eq_left lt.le,max_eq_right lt.le] using same⟩
    · intro i j a b ij ab
      have h := same_iff names nd (observed _ _ (inj.ne ij)) (observed _ _ (inj.ne ab))
      apply h.trans
      simpa only [Chart.digit,eq] using isom i j a b ij ab

theorem full : Erdos132.SixHereditary.Complete 4 keys :=
  Erdos132.SixHereditary.complete_of_covers physical (by decide +kernel)

end Erdos132.FourSixClassification
#print axioms Erdos132.FourSixClassification.physical
#print axioms Erdos132.FourSixClassification.full
