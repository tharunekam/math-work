import EdgeDistanceBand

/-! At n=q² there is a canonical placement of all fibers. The complete
loopless class template gives q(q-1) distinct directed incidences per row. -/
namespace Ramsey552.SquareEdgeDistance
open Lean.Grind PrincipalColors FiniteGroupImages AffineTranslation DisruptedEdges

def place {A:Type} (N:Numbering A q) (x:DenseTable.Vertex q A):Fin (q^2) := by
  refine ⟨x.1.val*q+(N.index x.2).val,?_⟩
  have bound:=Nat.mul_le_mul_right q (show x.1.val+1≤q from x.1.isLt)
  rw [Nat.succ_mul] at bound
  have last:=(N.index x.2).isLt
  rw [Nat.pow_two]
  omega

theorem injective {A:Type} (N:Numbering A q) (x y:DenseTable.Vertex q A) (e:place N x=place N y):x=y:=by
  have eq:=congrArg Fin.val e
  change x.1.val*q+(N.index x.2).val=y.1.val*q+(N.index y.2).val at eq
  have left: x.1.val=y.1.val:=by
    have xlt:=(N.index x.2).isLt
    have ylt:=(N.index y.2).isLt
    by_cases lt:x.1.val<y.1.val
    · have bound:=Nat.mul_le_mul_right q lt
      rw [Nat.succ_mul] at bound
      omega
    · by_cases gt:y.1.val<x.1.val
      · have bound:=Nat.mul_le_mul_right q gt
        rw [Nat.succ_mul] at bound
        omega
      · omega
  rw [left] at eq
  have snd:N.index x.2=N.index y.2:=Fin.ext (by omega)
  exact Prod.ext (Fin.ext left) ((N.right _).symm.trans ((congrArg N.value snd).trans (N.right _)))

private theorem degree {q:Nat} (i:Fin q):
    (List.finRange q).countP (fun j=>decide (i≠j))=q-1:=by
  have key (xs:List (Fin q)) (nd:xs.Nodup):
      xs.countP (fun j=>decide (i=j))=if i∈xs then 1 else 0:=by
    induction xs with
    | nil=>simp
    | cons a xs ih=>
      have both:=List.nodup_cons.mp nd
      by_cases eq:i=a
      · subst a;simp [ih both.2,both.1]
      · simp [eq,ih both.2]
  have part:=EditedRows.split_count (List.finRange q) (fun _=>true) (fun j=>decide (i=j))
  have one: (List.finRange q).countP (fun j=>decide (i=j))=1:=by
    simpa only [List.mem_finRange,if_true] using key (List.finRange q) (List.nodup_finRange _)
  have comp:(fun j:Fin q=>!(decide (i=j)))=(fun j=>decide (i≠j)):=by funext j;simp
  simp only [Bool.true_and,List.countP_true,List.length_finRange,one,comp] at part
  omega

/-- In arbitrarily large odd square orders q² the full q-by-q off-diagonal
template is necessarily far in actual edges from every quadrilateral-free graph. -/
theorem uncovered (h K:Nat) (two:2≤h):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (A:Type) [IntModule A] (N:Numbering A (k+1))
      (rows:Fin (k+1)→Morphism A) (L r s:Fin (k+1)→A) (G:Fin ((k+1)^2)→Fin ((k+1)^2)→Prop),
      Std.Symm G → Std.Irrefl G → ¬LiteralFour.HasFour G →
      ∃ i:Fin (k+1),(h-1)*(k*(k+1))≤h*lost N (translate (fun a j=>(rows a).fn (L j)) r s)
          G (place N) (fun i j=>i≠j) i+5*(k+1):=by
  obtain ⟨k,big,tk,even,all⟩:=EdgeDistanceBand.uncovered 0 0 0 h K two
  refine ⟨k,big,tk,even,?_⟩
  intro A _ N rows L r s G sym irr free
  have upper:(k+1)^2<(k+3)^2:=by simpa only [Nat.pow_two] using Nat.mul_self_lt_mul_self (show k+1<k+3 by omega)
  apply all ((k+1)^2) (k+1) (k+1) A N (by simp) (by simpa using upper)
    (by simp [Nat.pow_two]) (by simp) (by omega) (by omega) rows L r s (fun i j=>i≠j) G (place N)
    sym irr free (injective N)
  intro i
  rw [degree]
  omega

#print axioms injective
#print axioms uncovered
end Ramsey552.SquareEdgeDistance
