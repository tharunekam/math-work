import DenseTable

/-! Three consecutive class labels form one part, independent of the
underlying nine-element ring. -/
namespace Ramsey552.TranslationBlocks

def part (i : Fin 9) : Fin 3 := ⟨i.val/3,by have:=i.isLt;omega⟩
def digit (i : Fin 9) : Fin 3 := ⟨i.val%3,Nat.mod_lt _ (by decide)⟩
def Edge (i j : Fin 9) : Prop := part i ≠ part j
instance : DecidableRel Edge := fun i j=>inferInstanceAs (Decidable (part i ≠ part j))

theorem index_distinct {i j : Fin 9} (same : part i=part j) (equal : digit i=digit j) : i=j := by
  apply Fin.ext
  have hp:=congrArg Fin.val same
  have hd:=congrArg Fin.val equal
  change i.val/3=j.val/3 at hp
  change i.val%3=j.val%3 at hd
  omega

theorem degree : ∀ i,(List.finRange 9).countP (fun j=>decide (Edge i j))=6 := by decide

private theorem third : ∀ a b c d : Fin 3, a≠b → a≠c → b≠c → a≠d → b≠d → c=d := by decide

theorem common_part {i j u v : Fin 9} (a:Edge i u) (b:Edge j u) (c:Edge i v) (d:Edge j v) :
    part i=part j ∨ part u=part v := by
  by_cases h:part i=part j
  · exact Or.inl h
  · exact Or.inr (third _ _ _ _ h a b c d)

/-- Every translated matching table whose rectangles separate whenever
a pair lies in one three-element part gives unique common neighbors. -/
theorem common_unique {R : Type u} (add : R→R→R) (table : Fin 9→Fin 9→R)
    (left : ∀ x y z,add x z=add y z→x=y) (right : ∀ x y z,add x y=add x z→y=z)
    (separate : ∀ i j u v x y z w, i≠j → u≠v → (part i=part j ∨ part u=part v) →
      add x z=table i u → add y z=table j u → add x w=table i v → add y w=table j v → False)
    {x y z w : DenseTable.Vertex 9 R} (xy:x≠y)
    (xz:DenseTable.Adj add table Edge x z) (yz:DenseTable.Adj add table Edge y z)
    (xw:DenseTable.Adj add table Edge x w) (yw:DenseTable.Adj add table Edge y w) : z=w := by
  have rows:x.1≠y.1 := by
    intro same
    apply xy
    apply Prod.ext same
    apply left _ _ z.2
    rw [xz.2,yz.2,same]
  by_cases cols:z.1=w.1
  · apply Prod.ext cols
    apply right x.2 _ _
    rw [xz.2,xw.2,cols]
  · exact False.elim (separate _ _ _ _ _ _ _ _ rows cols (common_part xz.1 yz.1 xw.1 yw.1)
      xz.2 yz.2 xw.2 yw.2)

#print axioms index_distinct
#print axioms degree
#print axioms common_part
#print axioms common_unique
end Ramsey552.TranslationBlocks
