import TwinsAllot
import SparseFresh

/-! # Generate the two packed incidence tables from the parent matrix
Session sess-20261210-0059-a615. -/
namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search

abbrev Arc := Bool × V × V

def arcOk (R : Inc) (a : Arc) := side R a.1 a.2.1 a.2.2 = true

def coreArcs (b : Bool) (s : Bool) : List Arc :=
  ((List.finRange 3).map fun i => (s,0,Fin.ofNat 35 (1+i.val))) ++
  ((List.finRange 6).map fun i => (!s,Fin.ofNat 35 (1+i.val/2),Fin.ofNat 35 (4+i.val))) ++
  ((List.finRange 12).map fun i => (s,parent i,leaf b i))

def matchArcs (b : Bool) (M : Mat) : List Arc :=
  (List.finRange 6).flatMap fun i =>
    ((List.finRange 6).filter (M i)).map fun j =>
      (false,leaf b (wing M true j i),leaf b (wing M false i j))

def restArcs (b : Bool) (M : Mat) (s : Bool) : List Arc :=
  (List.finRange 12).flatMap fun i =>
    (List.range (need b M s i)).map fun k =>
      (s,nextLabel (prefixSum (need b M s) i + k),leaf b i)

def layout (b : Bool) (M : Mat) : List Arc :=
  coreArcs b false ++ coreArcs b true ++ matchArcs b M ++
    restArcs b M false ++ restArcs b M true

def addArc (g : Table) (a : Arc) := g.addI a.1 a.2.1 a.2.2

def build (b : Bool) (M : Mat) : Table := (layout b M).foldl addArc {}

variable {b : Bool} {M : Mat} {R : Inc}

theorem layout_ok (t : Trees b R) (al : Positioned b R M)
    (extra : ∀ s i x, x ∈ allot b M s i → Down b R s i x) :
    ∀ a ∈ layout b M, arcOk R a := by
  have base (s : Bool) : ∀ a ∈ coreArcs b s, arcOk R a := by
    intro a ha
    simp only [coreArcs,List.mem_append,List.mem_map] at ha
    rcases ha with (⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
    · exact t.one s i
    · exact t.two s i
    · exact t.last s i
  have pairs : ∀ a ∈ matchArcs b M, arcOk R a := by
    intro a ha
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (al.claim (s := false) (i := i) (j := j) (List.mem_filter.mp hj).2).2.2
  have extras (s : Bool) : ∀ a ∈ restArcs b M s, arcOk R a := by
    intro a ha
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    exact (extra s i _ (mem_image.mpr ⟨k,mem_range.mpr (List.mem_range.mp hk),rfl⟩)).2
  intro a ha
  simp only [layout,List.mem_append] at ha
  rcases ha with (((u|u)|u)|u)|u
  · exact base false a u
  · exact base true a u
  · exact pairs a u
  · exact extras false a u
  · exact extras true a u

def Fits (R : Inc) (g : Table) :=
  SymmI g ∧ Admissible g (fun s x y => side R s x y = true)

theorem pack_arcs (L : List Arc) (ok : ∀ a ∈ L, arcOk R a)
    (g : Table) (hg : Fits R g) : Fits R (L.foldl addArc g) := by
  induction L generalizing g with
  | nil => exact hg
  | cons a L ih =>
    apply ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    have e : side R a.1 a.2.1 a.2.2 = true := ok a (by simp)
    have rev : side R (!a.1) a.2.2 a.2.1 = true := by rw [side_flip]; exact e
    exact ⟨hg.1.add _ _ _,(hg.2.put e).put rev⟩

theorem fits_build (t : Trees b R) (al : Positioned b R M)
    (extra : ∀ s i x, x ∈ allot b M s i → Down b R s i x) :
    Fits R (build b M) := by
  apply pack_arcs _ (layout_ok t al extra)
  refine ⟨?_,empty_ok _⟩
  intro s x y
  simp [empty_row]

def packedSeed (k : Fin 174) : ℕ × ℕ :=
  let g := build (decide (kind k = 10)) (Cage70.Twins.mask (Cage70.Twins.seed k))
  (g.pt,g.ln)

end Cage70.Twins
#print axioms Cage70.Twins.layout_ok
#print axioms Cage70.Twins.fits_build
