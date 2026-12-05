import CycleBlocks

/-! In an odd leave cycle the internal neighbors are either absent or form a reflected pair. -/
namespace Ramsey552.OddBlock
open CutIncidence EdgePentagons RegularOrders HostDeletion LeaveMatrix CycleTransport CycleBlocks

private theorem translated (B : Table) (unit : ∀x y,B (x+1) (y+1)=B x y) (x y z : Int) :
    B (x+z) (y+z)=B x y := by
  have step (a b : Int) (m : Nat) : B (a+(m:Int)) (b+(m:Int))=B a b := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Int.natCast_succ,←Int.add_assoc,←Int.add_assoc,unit,ih]
  by_cases nonneg : 0≤z
  · simpa only [Int.toNat_of_nonneg nonneg] using step x y z.toNat
  · have shift := step (x+z) (y+z) (-z).toNat
    rw [Int.toNat_of_nonneg (by omega),show x+z+(-z)=x by omega,
      show y+z+(-z)=y by omega] at shift
    exact shift.symm

private theorem moved {n k a : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    (C : Cycle G a) (odd : a%2=1) (x y z : Int)
    (edge : G.adj (C.vertex x) (C.vertex y)) :
    G.adj (C.vertex (x+z)) (C.vertex (y+z)) := by
  let B := block C C
  have zero (i : Int) : B i i=0 := by simp [B,block,inc,G.loopless]
  have per (i j : Int) : B i (j+a)=B i j := by simp [B,block,C.periodic]
  have sym (i j : Int) : B i j=B j i := by
    by_cases adj : G.adj (C.vertex i) (C.vertex j)
    · simp [B,block,inc,adj,G.symm adj]
    · have ne : ¬G.adj (C.vertex j) (C.vertex i) := fun e=>adj (G.symm e)
      simp [B,block,inc,adj,ne]
  have val := translated B (diagonal B (wave reg C C) zero odd per sym) x y z
  by_cases yes : G.adj (C.vertex (x+z)) (C.vertex (y+z))
  · exact yes
  · simp [B,block,inc,edge,yes] at val

private theorem cancel_two {a : Nat} (odd : a%2=1) (d : Int) (divide : (a:Int)∣2*d) :
    (a:Int)∣d := by
  obtain ⟨q,eq⟩ := divide
  have ao : (a:Int)%2=1 := by omega
  have ev : q%2=0 := by
    have h := congrArg (fun z:Int=>z%2) eq
    change (2*d)%2=((a:Int)*q)%2 at h
    rw [Int.mul_emod,Int.mul_emod (a:Int),ao] at h
    omega
  refine ⟨q/2,?_⟩
  have twice : q=(q/2)+(q/2) := by omega
  have exp : (a:Int)*q=(a:Int)*(q/2)+(a:Int)*(q/2) := by
    conv => lhs; rw [twice,Int.mul_add]
  omega

/-- An existing internal neighbor determines every internal neighbor, and its
reflected partner is a distinct internal neighbor. -/
theorem neighbors {n k a : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    (C : Cycle G a) (odd : a%2=1) (period : ∀i j,C.vertex i=C.vertex j ↔ (a:Int)∣i-j)
    (x y : Int) (edge : G.adj (C.vertex x) (C.vertex y)) :
    C.vertex (2*x-y)≠C.vertex y ∧
    ∀j, G.adj (C.vertex x) (C.vertex j) ↔ C.vertex j=C.vertex y ∨ C.vertex j=C.vertex (2*x-y) := by
  have reflEdge : G.adj (C.vertex x) (C.vertex (2*x-y)) := by
    have e := moved reg C odd y x (x-y) (G.symm edge)
    rwa [show y+(x-y)=x by omega,show x+(x-y)=2*x-y by omega] at e
  have sep : C.vertex (2*x-y)≠C.vertex y := by
    intro eq
    have dm := (period _ _).mp eq
    rw [show 2*x-y-y=2*(x-y) by omega] at dm
    have eq' := (period x y).mpr (cancel_two odd _ dm)
    rw [eq'] at edge
    exact G.loopless _ edge
  refine ⟨sep,?_⟩
  intro j
  constructor
  · intro ej
    by_cases same : C.vertex j=C.vertex y
    · exact Or.inl same
    · right
      have e1 := moved reg C odd y x (j-x) (G.symm edge)
      have e2 := moved reg C odd j x (y-x) (G.symm ej)
      rw [show y+(j-x)=j+y-x by omega,show x+(j-x)=j by omega] at e1
      rw [show j+(y-x)=j+y-x by omega,show x+(y-x)=y by omega] at e2
      have eq : C.vertex (j+y-x)=C.vertex x := by
        by_cases eq : C.vertex (j+y-x)=C.vertex x
        · exact eq
        · exact (same (G.unique eq e1 ej e2 edge)).elim
      have dv := (period _ _).mp eq
      apply (period _ _).mpr
      rwa [show j-(2*x-y)=j+y-x-x by omega]
  · rintro (eq|eq)
    · rwa [eq]
    · rwa [eq]

#print axioms neighbors
end Ramsey552.OddBlock
