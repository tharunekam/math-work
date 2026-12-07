import FieldExceptionalMeasured
import FieldExceptionalFrequency
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos132.FieldTables.Exceptional
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (pairMultiplicity)
open Leaves

def hitPairs (d : Diagram) (c : Nat) : Finset (Fin d.size × Fin d.size) :=
  Finset.univ.filter (fun e => e.1<e.2 ∧ d.edge e.1.val e.2.val=c)

def hit (d : Diagram) (c : Nat) := (hitPairs d c).card

def impossibleNine (d : Diagram) : Bool :=
  decide (7<hit d 4+2 ∨ 55<
    max 12 (hit d 0)+max 12 (hit d 1)+max 12 (hit d 2)+max 12 (hit d 3)+hit d 4+2)

/-- For nine selected points containing the entire maximum core, both remaining
sites add separate diameter spokes. All earlier counts and their popular lower
bounds pertain to the very same original five lengths. -/
theorem nine_budget {A : Finset Plane} {n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : ElevenCoreContext A n x R) {d : Diagram} (nine : d.size=9)
    (f : Fin d.size ↪ Plane) (inA : ∀ i,f i∈A) (actual : Actual d f R)
    (covers : ∀ i : Fin n,∃ a : Fin d.size,f a=x i.val)
    (bad : impossibleNine d=true) : False := by
  classical
  letI : Nonempty (Fin d.size) := ⟨⟨0,by omega⟩⟩
  let T := Finset.univ.map f
  let O := A\T
  have sub : T⊆A := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
    exact inA i
  have two : O.card=2 := by
    dsimp only [O]
    rw [Finset.card_sdiff_of_subset sub,ctx.size]
    simp [T,nine]
  have inT {p : Plane} (hp : p∈physicalCore n x) : p∈T := by
    obtain ⟨i,hi,rfl⟩ := mem_physicalCore.mp hp
    obtain ⟨a,ha⟩ := covers ⟨i,hi⟩
    exact Finset.mem_map.mpr ⟨a,Finset.mem_univ a,ha⟩
  have ord (k : Nat) : ∀ e∈hitPairs d k,e.1<e.2 := fun e he => (mem_filter.mp he).2.1
  have edge (k : Nat) (hk : k≤4) : ∀ e∈hitPairs d k,dist (f e.1) (f e.2)=R k := by
    intro e he
    obtain ⟨lt,col⟩ := (mem_filter.mp he).2
    have h := actual e.1 e.2 lt.ne
    rw [col] at h
    exact (sq_eq_sq₀ dist_nonneg (ctx.nonneg k hk)).mp h
  have low (k : Nat) (short : k<4) : max 12 (hit d k)≤pairMultiplicity A (R k) := by
    apply max_le (ctx.popular k short)
    simpa [hit] using indexed_lower f inA (hitPairs d k) (ord k) (edge k short.le) ∅
      (Finset.empty_subset _) (by simp) (by simp)
  have diam : hit d 4+2≤pairMultiplicity A (R 4) := by
    rw [←two]
    apply indexed_lower f inA (hitPairs d 4) (ord 4) (edge 4 le_rfl) O
    · exact fun p hp => (Finset.mem_sdiff.mp hp).1
    · intro u hu i eq
      exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,eq.symm⟩)
    · intro u hu
      obtain ⟨ua,no⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨b,hb,dd⟩ := diameter_neighbour ctx.inSet ctx.maximal ua (fun h => no (inT h))
      obtain ⟨a,_,eq⟩ := Finset.mem_map.mp (inT hb)
      exact ⟨a,eq.symm ▸ dd⟩
  have total := five_sum ctx
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Fin.sum_univ_zero,Nat.zero_add,
    Nat.add_zero] at total
  have f0 := low 0 (by decide)
  have f1 := low 1 (by decide)
  have f2 := low 2 (by decide)
  have f3 := low 3 (by decide)
  have rare := ctx.rare
  have final := of_decide_eq_true bad
  change 7<hit d 4+2 ∨ 55<max 12 (hit d 0)+max 12 (hit d 1)+max 12 (hit d 2)+
    max 12 (hit d 3)+hit d 4+2 at final
  rcases final with h|h <;> omega

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.nine_budget
