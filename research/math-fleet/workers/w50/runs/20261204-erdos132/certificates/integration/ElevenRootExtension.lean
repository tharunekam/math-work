import FieldCatalogueEmbedding
import PhysicalStarRules

noncomputable section
namespace Erdos132.ElevenRootExtension
open Finset Erdos132.PlanarGram Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open Erdos132.ReflectedPattern (colour)
open Erdos132.PatternRestriction (Colouring Realizable label)
open Erdos132.StarRuleGeometry (Base edge)
open Erdos132.PhysicalStarRules (Agrees)

private theorem five_squares {S : Finset Plane} {n : ℕ} {x : ℕ→Plane} {R : ℕ→ℝ}
    (c : ElevenCoreContext S n x R) : Function.Injective (fun i : Fin 5=>(R i.val)^2) := by
  intro i j same
  have a : i.val≤4 := Nat.le_of_lt_succ i.isLt
  have b : j.val≤4 := Nat.le_of_lt_succ j.isLt
  have eq := (sq_eq_sq₀ (c.nonneg _ a) (c.nonneg _ b)).mp same
  by_cases ii : i.val<4
  · by_cases jj : j.val<4
    · have h : (⟨i.val,ii⟩:Fin 4)=⟨j.val,jj⟩ := c.injective eq
      exact Fin.ext (congrArg Fin.val h)
    · have q : j.val=4 := by omega
      rw [q] at eq
      exact ((c.top _ ii).ne eq).elim
  · have q : i.val=4 := by omega
    by_cases jj : j.val<4
    · rw [q] at eq
      exact ((c.top _ jj).ne eq.symm).elim
    · exact Fin.ext (by omega)

/-- Turn a one-site extension of a concrete canonical root into exactly the
five-colour row table consumed by the geometric leaf checker. The new label 4
is the actual diameter and the old colour names stay fixed on every core edge. -/
theorem actual_extension {S : Finset Plane} {n w : ℕ} {x : ℕ→Plane} {R : ℕ→ℝ}
    (c : ElevenCoreContext S n x R) (short : n<11) (base : Base)
    (decode : ∀i j : Fin n,i<j → base i.val j.val=(colour (k:=4) w i j).val)
    (core : ∀i j : Fin n,i<j → sqDist (x i.val) (x j.val)=(R (colour (k:=4) w i j).val)^2) :
    ∃ (g : Colouring (n+1) 5) (f : ℕ→ℕ), (∀i,f i<5) ∧ Agrees g base n f ∧ Realizable g := by
  classical
  have coreMem (i : Fin n) : x i.val∈physicalCore n x := mem_physicalCore.mpr ⟨i.val,i.isLt,rfl⟩
  obtain ⟨z,hz,out⟩ : ∃z∈S,z∉physicalCore n x := by
    by_contra! all
    have le := card_le_card (show S⊆physicalCore n x from fun _ h => all _ h)
    rw [c.size,core_card c] at le
    omega
  have outside (i : Fin n) : x i.val≠z := fun h=>out (h ▸ coreMem i)
  have spoke (i : Fin n) : ∃k : Fin 5,dist (x i.val) z=R k.val := by
    obtain ⟨k,hk,e⟩ := c.measured _ (c.inSet (coreMem i)) _ hz (outside i)
    exact ⟨⟨k,by omega⟩,e⟩
  choose s hs using spoke
  let f (i : ℕ) := if h : i<n then (s ⟨i,h⟩).val else 0
  let p (i : Fin (n+1)) := if i.val<n then x i.val else z
  let g : Colouring (n+1) 5 := fun i j=>⟨(edge base n f i.val j.val)%5,Nat.mod_lt _ (by decide)⟩
  have fr (i) : f i<5 := by
    by_cases h : i<n
    · simpa only [f,dif_pos h] using (s ⟨i,h⟩).isLt
    · simp [f,h]
  have pi : Function.Injective p := by
    intro i j eq
    by_cases hi : i.val<n
    · by_cases hj : j.val<n
      · apply Fin.ext
        by_contra diff
        exact c.distinct i.val hi j.val hj diff (by simpa [p,hi,hj] using eq)
      · exact (outside ⟨i.val,hi⟩ (by simpa [p,hi,hj] using eq)).elim
    · by_cases hj : j.val<n
      · exact (outside ⟨j.val,hj⟩ (by simpa [p,hi,hj] using eq.symm)).elim
      · apply Fin.ext
        have ii := i.isLt
        have jj := j.isLt
        omega
  have asc (i j : Fin (n+1)) (lt : i<j) :
      (g i j).val=edge base n f i.val j.val ∧ sqDist (p i) (p j)=(R (g i j).val)^2 := by
    have lt' : i.val<j.val := lt
    have lo : i.val<n := by have := j.isLt; omega
    by_cases hi : j.val<n
    · let a : Fin n := ⟨i.val,lo⟩
      let b : Fin n := ⟨j.val,hi⟩
      have ab : a<b := lt'
      have e : edge base n f i.val j.val=(colour (k:=4) w a b).val := by
        simpa only [edge,max_eq_right lt'.le,min_eq_left lt'.le,if_neg hi.ne] using decode a b ab
      have eq : (g i j).val=(colour (k:=4) w a b).val := by
        change (edge base n f i.val j.val)%5=_
        rw [e,Nat.mod_eq_of_lt (show (colour (k:=4) w a b).val<5 by have := (colour (k:=4) w a b).isLt; omega)]
      exact ⟨eq.trans e.symm,by simpa only [p,if_pos lo,if_pos hi,eq] using core a b ab⟩
    · have endpt : j.val=n := by have := j.isLt; omega
      have e : edge base n f i.val j.val=f i.val := by
        simp only [edge,max_eq_right lt'.le,min_eq_left lt'.le,if_pos endpt]
      have eq : (g i j).val=f i.val := by change (edge base n f i.val j.val)%5=_; rw [e,Nat.mod_eq_of_lt (fr _)]
      refine ⟨eq.trans e.symm,?_⟩
      change (dist (p i) (p j))^2=_
      rw [eq]
      simpa only [p,if_pos lo,if_neg hi,f,dif_pos lo] using congrArg (fun v : ℝ=>v^2) (hs ⟨i.val,lo⟩)
  refine ⟨g,f,fr,?_,p,(fun i : Fin 5=>(R i.val)^2),pi,five_squares c,fun i j h=>(asc i j h).2⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · simpa only [label,min_eq_left lt.le,max_eq_right lt.le] using (asc i j lt).1
  · rw [label,min_eq_right gt.le,max_eq_left gt.le,Erdos132.StarRuleGeometry.edge_comm base n f i.val j.val]
    exact (asc j i gt).1

/-- A checked five-colour obstruction for all added spoke rows yields the
canonical global root exclusion required by the eleven-site theorem. -/
theorem root_excluded_of_no_extension {n w : ℕ} (short : n<11) (base : Base)
    (decode : ∀i j : Fin n,i<j → base i.val j.val=(colour (k:=4) w i j).val)
    (closed : ∀(g : Colouring (n+1) 5) (f : ℕ→ℕ), (∀i,f i<5) →
      Agrees g base n f → ¬Realizable g) : RootExcluded n w := by
  intro A x R context measured
  obtain ⟨g,f,range,agree,real⟩ := actual_extension context short base decode measured
  exact closed g f range agree real

theorem excluded_of_no_extension {n w : ℕ} (short : n<11) (base : Base)
    (decode : ∀i j : Fin n,i<j → base i.val j.val=(colour (k:=4) w i j).val)
    (closed : ∀(g : Colouring (n+1) 5) (f : ℕ→ℕ), (∀i,f i<5) →
      Agrees g base n f → ¬Realizable g) : GlobalRootExcluded n w :=
  global_of_excluded (root_excluded_of_no_extension short base decode closed)

end Erdos132.ElevenRootExtension
#print axioms Erdos132.ElevenRootExtension.actual_extension
#print axioms Erdos132.ElevenRootExtension.excluded_of_no_extension
