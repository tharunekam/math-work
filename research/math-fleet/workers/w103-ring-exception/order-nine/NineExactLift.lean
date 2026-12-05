import NineRegularLift

/-! The exact degree limit six for every full matching lift over a
nine-element nonfield. This proof uses only a numbering and core ring laws. -/
namespace Ramsey552.NineExactLift
open Lean.Grind TranslationBlocks TranslationCycles NineRingLaws

variable {R:Type u} [CommRing R]

def Nonfield (R:Type u) [CommRing R] : Prop :=
  ∃ a:R,a≠0 ∧ ∀ z:R,a*z≠1

private theorem divisors (N:Numbering R) (nf:Nonfield R) :
    ∃ a b:R,a≠0 ∧ b≠0 ∧ a*b=0 ∧ 3*a=0 ∧ 3*b=0 := by
  have nine:=nine_zero N
  by_cases char:(3:R)=0
  · obtain ⟨a,an,nonunit⟩:=nf
    have collisions:∃ i j:Fin 9,i≠j ∧ a*N.value i=a*N.value j := by
      apply Classical.byContradiction
      intro none
      have inj (i j:Fin 9) (e:a*N.value i=a*N.value j) : i=j :=
        Classical.byContradiction (fun ne=>none ⟨i,j,ne,e⟩)
      obtain ⟨i,hi⟩:=NineRegularLift.onto N (fun i=>a*N.value i) inj 1
      exact nonunit (N.value i) hi
    obtain ⟨i,j,ne,e⟩:=collisions
    let b:=N.value i-N.value j
    have nz:b≠0 := by
      intro zero
      change N.value i-N.value j=0 at zero
      have eq:N.value i=N.value j := by grind
      exact ne ((N.left _).symm.trans ((congrArg N.index eq).trans (N.left _)))
    refine ⟨a,b,an,nz,?_,?_,?_⟩
    · change a*(N.value i-N.value j)=0;grind
    · rw [char];grind
    · rw [char];grind
  · refine ⟨3,3,char,char,?_,?_,?_⟩ <;> calc
      (3:R)*3=9 := by grind
      _=0 := nine

private theorem positions : ∀ a:Fin 3,a=0 ∨ a=1 ∨ a=2 := by decide

private theorem cosets (N:Numbering R) (a:R) (nonzero:a≠0) (order:3*a=0) :
    ∃ (color:R→Fin 3) (digit:R→R) (base:Fin 3→R),
      ∀ x:R,x=base (color x)+digit x*a := by
  let f (i:Fin 9):=N.index (N.value i+a)
  have step (i:Fin 9) : N.value (f i)=N.value i+a := N.right _
  have iv {i j:Fin 9} (h:N.value i=N.value j) : i=j :=
    (N.left _).symm.trans ((congrArg N.index h).trans (N.left _))
  have per (i:Fin 9) : f (f (f i))=i := by
    apply iv
    rw [step,step,step]
    grind
  have free (i:Fin 9) : f i≠i := by
    intro e
    have h:=step i
    rw [e] at h
    exact nonzero (by grind)
  obtain ⟨centers,inject⟩:=period_three f per free
  let L (i:Fin 9):=N.value (move f (digit i) (centers (part i)))
  have inj (i j:Fin 9) (eq:L i=L j) : i=j := inject i j (iv eq)
  have all (x:R):∃ i,L i=x := NineRegularLift.onto N L inj x
  let pick (x:R):=Classical.choose (all x)
  have image (x:R):L (pick x)=x := Classical.choose_spec (all x)
  have mv (b:Fin 3) (i:Fin 9) : N.value (move f b i)=N.value i+nval b.val*a := by
    rcases positions b with rfl|rfl|rfl
    · change N.value i=N.value i+0*a;grind
    · change N.value (f i)=N.value i+1*a;rw [step];grind
    · change N.value (f (f i))=N.value i+2*a;rw [step,step];grind
  refine ⟨fun x=>part (pick x),fun x=>nval (digit (pick x)).val,fun b=>N.value (centers b),?_⟩
  intro x
  exact (image x).symm.trans (mv _ _)

private theorem sub_congr {a b c d:R} (ab:a=b) (cd:c=d) : a-c=b-d := by rw [ab,cd]

/-- Two distinct rows and two distinct common neighbors occur above
degree six over every nine-element nonfield, for all label maps. -/
theorem obstruction (N:Numbering R) (nf:Nonfield R) {k:Nat} (large:6<k) (L:Fin 9→R)
    (E:Fin 9→Fin 9→Prop) [DecidableRel E]
    (degree:∀ i,k≤(List.finRange 9).countP (fun j=>decide (E i j))) :
    ∃ x y z w:DenseTable.Vertex 9 R,x≠y ∧ z≠w ∧
      DenseTable.Adj (·+·) (fun i j=>L i*L j) E x z ∧ DenseTable.Adj (·+·) (fun i j=>L i*L j) E y z ∧
      DenseTable.Adj (·+·) (fun i j=>L i*L j) E x w ∧ DenseTable.Adj (·+·) (fun i j=>L i*L j) E y w := by
  obtain ⟨a,b,an,bn,killed,ap,bp⟩:=divisors N nf
  obtain ⟨A,da,ba,showA⟩:=cosets N a an ap
  obtain ⟨B,db,bb,showB⟩:=cosets N b bn bp
  refine DenseTable.witness (0:R) (·+·) (·-·) (fun x=>by grind) (fun x y=>by grind)
    (fun i j=>L i*L j) E (fun i=>A (L i)) (fun i=>B (L i)) ?_ (by decide) (by omega) degree
  intro i j u v row col
  have first:L j-L i=(da (L j)-da (L i))*a := calc
    _=(ba (A (L j))+da (L j)*a)-(ba (A (L i))+da (L i)*a) := sub_congr (showA _) (showA _)
    _=_ := by rw [row];grind
  have second:L u-L v=(db (L u)-db (L v))*b := calc
    _=(bb (B (L u))+db (L u)*b)-(bb (B (L v))+db (L v)*b) := sub_congr (showB _) (showB _)
    _=_ := by rw [col];grind
  have eq:(L j-L i)*(L u-L v)=0 := calc
    _=((da (L j)-da (L i))*(db (L u)-db (L v)))*(a*b) := by rw [first,second];grind
    _=0 := by rw [killed];grind
  grind

def Feasible (R:Type u) [CommRing R] (k:Nat) : Prop :=
  ∃ (L:Fin 9→R) (E:Fin 9→Fin 9→Prop) (D:DecidableRel E),
    (∀ i,k≤(List.finRange 9).countP (fun j=>@decide (E i j) (D i j))) ∧
    ∀ x y z w:DenseTable.Vertex 9 R,x≠y →
      DenseTable.Adj (·+·) (fun i j=>L i*L j) E x z → DenseTable.Adj (·+·) (fun i j=>L i*L j) E y z →
      DenseTable.Adj (·+·) (fun i j=>L i*L j) E x w → DenseTable.Adj (·+·) (fun i j=>L i*L j) E y w → z=w

/-- Six is attained in every nine-element ring. -/
theorem lower (N:Numbering R) : Feasible R 6 := by
  obtain ⟨L,_,_,_,_,free,_⟩:=NineRegularLift.attained N
  exact ⟨L,Edge,inferInstance,fun i=>by have:=TranslationBlocks.degree i;omega,free⟩

/-- Six is the exact maximum over all full multiplication-table lifts
of any nine-element commutative nonfield. -/
theorem maximum (N:Numbering R) (nf:Nonfield R) : Feasible R 6 ∧ ∀ k, Feasible R k→k≤6 := by
  refine ⟨lower N,?_⟩
  rintro k ⟨L,E,D,degree,free⟩
  letI:=D
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩:=obstruction N nf (by omega : 6<k) L E degree
  exact zw (free x y z w xy xz yz xw yw)

#print axioms obstruction
#print axioms lower
#print axioms maximum
end Ramsey552.NineExactLift
