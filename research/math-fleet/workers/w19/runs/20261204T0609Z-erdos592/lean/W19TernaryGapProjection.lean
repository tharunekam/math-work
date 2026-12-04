/- SPDX-License-Identifier: Apache-2.0
Every vertex-specific ternary recoding of genuine physical gaps, with any
first dummy, produces a bipartite pullback of the actual four-level graph.
-/
import W19FirstRunSemantics
import W19PrincipalPartition

namespace W19TernaryGapProjection
open W19FirstRunGraph W19FirstRunInvariant W19FirstRunSemantics Ordinal

private def side (k : Fin 4) : Fin 2 := if k=0 then 1 else 0
private def mask (k : Fin 4) (seen : Bool) : Nat :=
  if seen then #[3354880,332048,90124560,23085396240][k.val]!
  else if k=0 then 17 else 1
private def Live (k : Fin 4) (seen : Bool) : Option Nat→Prop
  | none => True
  | some z => z<56 ∧ (mask k seen).testBit z=true

private instance (k : Fin 4) (s : Bool) (o : Option Nat) : Decidable (Live k s o) := by
  cases o <;> unfold Live <;> infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem preserve : ∀ (k : Fin 4) (seen : Bool) (z : Fin 56) (o : Fin 2) (g : Fin 4),
    Live k seen (some z.val) → (seen=true → o=side k → g≠k) →
    Live k (seen || decide (o=side k)) (pair z.val (4*o.val+g.val)) := by decide

private theorem start : ∀ k : Fin 4,Live k false (some 0) := by decide
private theorem stop : ∀ (k : Fin 4) (s : Bool),¬Live k s (some 52) := by decide

private theorem emit_preserves {k : Fin 4} {seen : Bool} {z : Option Nat} (old : Live k seen z)
    (o : Fin 2) (v : Option (Fin 4)) (ban : seen=true → o=side k → v≠some k) :
    Live k (seen || (decide (o=side k) && v.isSome)) (z.bind (fun q=>readPair q (emit o.val v))) := by
  cases z with
  | none => trivial
  | some z =>
    cases v with
    | none => simpa [emit,readPair] using old
    | some g =>
      have step := preserve k seen ⟨z,old.1⟩ o g old (fun s e h=>ban s e (congrArg some h))
      simpa [emit,readPair] using step

def seen (v : Vertex) (n : Nat) : Bool := (List.range n).any fun t=>(v.leaf t).isSome

/-- A physical gap after this owner's first occurrence. -/
def Uses (v : Vertex) (k : Fin 4) : Prop := ∃ n,seen v n=true ∧ v.leaf n=some k

private theorem seen_succ (v : Vertex) (n : Nat) : seen v (n+1)=(seen v n || (v.leaf n).isSome) := by
  simp [seen,List.range_succ]

private theorem word_succ (x y : Vertex) (n : Nat) : pairWord x y (n+1) =
    (pairWord x y n ++ emit 0 (x.leaf n)) ++ emit 1 (y.leaf n) := by
  simp [pairWord,List.range_succ,List.append_assoc]

theorem arc_uses {x y : Vertex} (arc : Arc x y) (k : Fin 4) : Uses (if k=0 then y else x) k := by
  classical
  let v := if k=0 then y else x
  by_contra no
  have ban (n : ℕ) (prior : seen v n=true) : v.leaf n≠some k := fun eq=>no ⟨n,prior,eq⟩
  have safe (n : ℕ) : Live k (seen v n) (readPair 0 (pairWord x y n)) := by
    induction n with
    | zero => exact start k
    | succ n ih =>
      rw [word_succ,read_append,read_append,seen_succ]
      by_cases e : k=0
      · have sid : side k=1 := by simp [side,e]
        have vy : v=y := if_pos e
        rw [vy] at ih ⊢
        have p := emit_preserves ih 0 (x.leaf n) (by simp [sid])
        simp [sid] at p
        have q := emit_preserves p 1 (y.leaf n) (fun prior _ =>vy ▸ ban n (vy ▸ prior))
        simpa [sid] using q
      · have sid : side k=0 := by simp [side,e]
        have vx : v=x := if_neg e
        rw [vx] at ih ⊢
        have p := emit_preserves ih 0 (x.leaf n) (fun prior _ =>vx ▸ ban n (vx ▸ prior))
        simp [sid] at p
        have q := emit_preserves p 1 (y.leaf n) (by simp [sid])
        simpa [sid] using q
  obtain ⟨_,n,h⟩ := arc
  exact stop k _ (h n le_rfl ▸ safe n)

/-- Every vertex may independently omit a different proper physical gap. -/
def Ternary (x : Vertex) : Prop := ∃ k : Fin 4,¬Uses x k

theorem arc_bipartite {x y : Vertex} (hx : Ternary x) (arc : Arc x y) :
    ¬Uses x 0 ∧ Uses y 0 := by
  obtain ⟨k,miss⟩ := hx
  by_cases eq : k=0
  · exact ⟨eq ▸ miss,by simpa using arc_uses arc 0⟩
  · exact (miss (by simpa [eq] using arc_uses arc k)).elim

/-- Any such family of full omega-power order type has an independent full
suborder. The clock need not respect the ordinal order. -/
theorem full_independent {X : Type u} [LinearOrder X] [WellFoundedLT X] (a : Ordinal.{u})
    (ht : typeLT X=ω^a) (v : X→Vertex) (three : ∀ x,Ternary (v x)) :
    ∃ S : Set X,typeLT S=ω^a ∧ ∀x∈S,∀y∈S,¬Adj (v x) (v y) := by
  classical
  let col (x : X) := decide (Uses (v x) 0)
  obtain ⟨b,hb⟩ := W19PrincipalPartition.vertexPartition a col ht.ge
  let S := {x | col x=b}
  refine ⟨S,((type_set_le S).trans ht.le).antisymm hb,?_⟩
  intro x (hx : col x=b) y (hy : col y=b) edge
  have eq : col x=col y := hx.trans hy.symm
  rcases edge with xy|yx
  · obtain ⟨no,yes⟩ := arc_bipartite (three x) xy
    simp [col,no,yes] at eq
  · obtain ⟨no,yes⟩ := arc_bipartite (three y) yx
    simp [col,no,yes] at eq

end W19TernaryGapProjection
