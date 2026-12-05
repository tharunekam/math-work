import NineRingLaws

/-! Every commutative unital ring of order nine realizes a six-regular
C4-free full multiplication-table matching lift, in the core kernel. -/
namespace Ramsey552.NineRegularLift
open Lean.Grind TranslationBlocks NineRingLaws

variable {R:Type u} [CommRing R]

private theorem three : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2 := by decide

private theorem cancel_digits (nine:(9:R)=0) (a b:Fin 3) (different:a≠b) (x:R)
    (zero:(nval a.val-nval b.val)*x=0) : x=0 := by
  have nineX : (9:R)*x=0 := by rw [nine];grind
  have even (twice:(2:R)*x=0) : x=0 := calc
    x=9*x-4*(2*x) := by grind
    _=0 := by rw [nineX,twice];grind
  rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl <;>
    first | exact False.elim (different rfl)
          | (change (0-1)*x=0 at zero;grind)
          | (change (0-2)*x=0 at zero;apply even;calc
              (2:R)*x= -((0-2)*x) := by grind
              _=0 := by rw [zero];grind)
          | (change (1-0)*x=0 at zero;grind)
          | (change (1-2)*x=0 at zero;grind)
          | (change (2-0)*x=0 at zero;apply even;calc
              (2:R)*x=(2-0)*x := by grind
              _=0 := zero)
          | (change (2-1)*x=0 at zero;grind)

private def label (base:Fin 3→R) (i:Fin 9) := base (part i)+nval (digit i).val

private theorem cancel_same (N:Numbering R) (base:Fin 3→R) {i j:Fin 9} (ij:i≠j) (same:part i=part j)
    (x:R) (zero:(label base i-label base j)*x=0) : x=0 := by
  apply cancel_digits (nine_zero N) (digit i) (digit j) (fun e=>ij (index_distinct same e)) x
  unfold label at zero
  rw [same] at zero
  grind

private def slot (i:Fin 9) (a:Fin 6) : Fin 9 :=
  ⟨if a.val<3*(part i).val then a.val else a.val+3,by have:=a.isLt;split<;>omega⟩

private theorem slot_inj : ∀ (i:Fin 9) (a b:Fin 6),slot i a=slot i b→a=b := by decide
private theorem slot_image : ∀ i j:Fin 9,Edge i j ↔ ∃ a,slot i a=j := by decide

abbrev Adj (L:Fin 9→R) := DenseTable.Adj (·+·) (fun i j=>L i*L j) Edge

omit [CommRing R] in
/-- An injection from the nine labels covers every element. -/
theorem onto (N:Numbering R) (L:Fin 9→R) (inj:∀ i j,L i=L j→i=j) (x:R) :
    ∃ i,L i=x := by
  apply Classical.byContradiction
  intro no
  let f (i:Fin 9):=N.index (L i)
  have inv {x y:R} (e:N.index x=N.index y) : x=y := (N.right x).symm.trans ((congrArg N.value e).trans (N.right y))
  let xs:=(List.finRange 9).map f
  have nd : xs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 9).imp (fun e h=>e (inj _ _ (inv h))))
  have missing : N.index x∉xs := by rintro h;obtain ⟨i,_,e⟩:=List.mem_map.mp h;exact no ⟨i,inv e⟩
  have too:=(List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset (l₂:=List.finRange 9) (fun z _=>List.mem_finRange z)
  simp [xs] at too

private theorem equal_of_difference {a b:R} (h:a-b=0) : a=b := by grind

/-- The single class graph is the complete tripartite graph K_{3,3,3}.
The matching at a class edge uses the actual ring equation x+y=ij. -/
theorem attained (N:Numbering R) :
    ∃ L:Fin 9→R, (∀ i j,L i=L j→i=j) ∧ (∀ x,∃ i,L i=x) ∧
      (∀ x y : DenseTable.Vertex 9 R,Adj L x y→Adj L y x) ∧
      (∀ x : DenseTable.Vertex 9 R,¬Adj L x x) ∧
      (∀ x y z w:DenseTable.Vertex 9 R,x≠y→Adj L x z→Adj L y z→Adj L x w→Adj L y w→z=w) ∧
      (∀ x:DenseTable.Vertex 9 R,∃ f:Fin 6→DenseTable.Vertex 9 R,
        (∀ a b,f a=f b→a=b) ∧ ∀ y,Adj L x y↔∃ a,f a=y) := by
  obtain ⟨base,inj⟩:=partition N
  let L:=label base
  refine ⟨L,inj,onto N L inj,?_,fun _ h=>h.1 rfl,?_,?_⟩
  · intro x y h
    refine ⟨Ne.symm h.1,?_⟩
    have e:=h.2
    change x.2+y.2=L x.1*L y.1 at e
    change y.2+x.2=L y.1*L x.1
    grind
  · intro x y z w xy a b c d
    refine common_unique (·+·) (fun i j=>L i*L j) (fun _ _ _ h=>by grind) (fun _ _ _ h=>by grind) ?_ xy a b c d
    intro i j u v s t y z ij uv colors e1 e2 e3 e4
    have zero : (L i-L j)*(L u-L v)=0 := by grind
    rcases colors with row|column
    · have e:=cancel_same N base ij row _ zero
      exact uv (inj u v (equal_of_difference e))
    · have reverse:(L u-L v)*(L i-L j)=0 := by grind
      have e:=cancel_same N base uv column _ reverse
      exact ij (inj i j (equal_of_difference e))
  · intro x
    let f (a:Fin 6) : DenseTable.Vertex 9 R := (slot x.1 a,L x.1*L (slot x.1 a)-x.2)
    refine ⟨f,fun a b e=>slot_inj _ _ _ (congrArg Prod.fst e),?_⟩
    intro y
    constructor
    · intro h
      obtain ⟨a,ha⟩ := (slot_image _ _).mp h.1
      refine ⟨a,Prod.ext ha ?_⟩
      change L x.1*L (slot x.1 a)-x.2=y.2
      rw [ha]
      have e:=h.2
      change x.2+y.2=L x.1*L y.1 at e
      grind
    · rintro ⟨a,rfl⟩
      refine ⟨(slot_image _ _).mpr ⟨a,rfl⟩,?_⟩
      change x.2+(L x.1*L (slot x.1 a)-x.2)=L x.1*L (slot x.1 a)
      grind

#print axioms attained
end Ramsey552.NineRegularLift
