import PrimeGroupSize
import FullTableExceptNine
import FactorOrientation

/-! Rectangle obstructions for biadditive tables over finite additive groups.
The row and column labels are allowed to be different. -/
namespace Ramsey552.BilinearTable
open Lean.Grind PrincipalColors GroupScalar

structure Map (A:Type u) (C:Type v) [IntModule A] [IntModule C] where
  value:A→A→C
  add_left:∀ x y z,value (x+y) z=value x z+value y z
  add_right:∀ x y z,value x (y+z)=value x y+value x z

variable {A:Type u} {C:Type v} [IntModule A] [IntModule C]

private theorem zero_left (B:Map A C) (z:A):B.value 0 z=0 := by
  have h:=B.add_left 0 0 z
  rw [show (0:A)+0=0 from by grind] at h
  grind
private theorem zero_right (B:Map A C) (z:A):B.value z 0=0 := by
  have h:=B.add_right z 0 0
  rw [show (0:A)+0=0 from by grind] at h
  grind

private theorem scale_left (B:Map A C) (n:Nat) (x z:A):B.value (mulNat n x) z=mulNat n (B.value x z) := by
  induction n with
  | zero=>rw [zero,zero,zero_left]
  | succ n ih=>rw [succ,B.add_left,ih,succ]
private theorem scale_right (B:Map A C) (n:Nat) (x z:A):B.value x (mulNat n z)=mulNat n (B.value x z) := by
  induction n with
  | zero=>rw [zero,zero,zero_right]
  | succ n ih=>rw [succ,B.add_right,ih,succ]

private theorem rect (B:Map A C) (m:Nat) {x y u v:A} (row:∃ w,y=x+mulNat m w)
    (col:mulNat m u=mulNat m v) : B.value y u-B.value x u=B.value y v-B.value x v := by
  obtain ⟨w,rfl⟩:=row
  have eq:B.value (mulNat m w) u=B.value (mulNat m w) v:=by
    rw [scale_left,scale_left,←scale_right,←scale_right,col]
  rw [B.add_left,B.add_left];grind

private theorem transpose (B:Map A C) (m:Nat) {x y u v:A} (row:mulNat m x=mulNat m y)
    (col:∃ w,v=u+mulNat m w) : B.value y u-B.value x u=B.value y v-B.value x v := by
  obtain ⟨w,rfl⟩:=col
  have eq:B.value x (mulNat m w)=B.value y (mulNat m w):=by
    rw [scale_right,scale_right,←scale_left,←scale_left,row]
  rw [B.add_right,B.add_right];grind

/-- No multiplication, identity, associativity or symmetry is required. The
fiber values lie in an arbitrary additive abelian group C. -/
def Colored (q:Nat) (B:Map A C):Prop :=
    ∃ (r s:Nat) (R:A→Fin r) (S:A→Fin s),r*s=q ∧ 2≤r ∧ 2≤s ∧
      (∀ x y u v,R x=R y→S u=S v→B.value y u-B.value x u=B.value y v-B.value x v) ∧
      ∀ x y u v,S x=S y→R u=R v→B.value y u-B.value x u=B.value y v-B.value x v

theorem colors_of_scalar {q m:Nat} (N:Numbering A q) (mixed:MixedScalar A m) (B:Map A C):Colored q B := by
  obtain ⟨active,missing⟩:=mixed
  obtain ⟨r,s,R,S,size,hr,hs,rows,cols⟩:=FiniteGroupImages.factors N (morphism m) active missing
  exact ⟨r,s,R,S,size,hr,hs,fun _ _ _ _ x y=>rect B m (rows _ _ x) (cols _ _ y),
    fun _ _ _ _ x y=>transpose B m (cols _ _ x) (rows _ _ y)⟩

theorem colors {q:Nat} (N:Numbering A q) (two:2≤q) (nonpower:∀ p,Prime p→∀ d,q≠p^d) (B:Map A C):
    Colored q B := by
  obtain ⟨m,mixed⟩:=PrimeGroupSize.mixed N two nonpower
  exact colors_of_scalar N mixed B

/-- Includes groups of prime-power order whose exponent is not prime. -/
theorem colors_non_elementary {q:Nat} (N:Numbering A q) (two:2≤q)
    (not_elementary:∀ p,Prime p→∃ x:A,mulNat p x≠0) (B:Map A C):Colored q B := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,hp,kills⟩:=prime_exponent N two (fun m h=>no (colors_of_scalar N h B))
  obtain ⟨x,nz⟩:=not_elementary p hp
  exact nz (kills x)

def Repeated {t:Nat} (B:Map A C) (L M:Fin t→A) (E:Fin t→Fin t→Prop):Prop :=
  let table:=fun i j=>B.value (L i) (M j)
  ∃ x y z w:DenseTable.Vertex t C,x≠y ∧ z≠w ∧ DenseTable.Adj (·+·) table E x z ∧
    DenseTable.Adj (·+·) table E y z ∧ DenseTable.Adj (·+·) table E x w ∧ DenseTable.Adj (·+·) table E y w

theorem partial_colored {q t k:Nat} (B:Map A C) (colored:Colored q B) (L M:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E]
    (many:q<2*t) (dense:t+q.sqrt<2*k)
    (degree:∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) : Repeated B L M E := by
  obtain ⟨r,s,R,S,size,hr,hs,f,g⟩:=colored
  rcases FactorOrientation.orient size hr hs many dense with one|two
  · exact DenseTable.witness (0:C) (·+·) (·-·) (fun _=>by grind) (fun _ _=>by grind)
      (fun i j=>B.value (L i) (M j)) E (fun i=>R (L i)) (fun j=>S (M j))
      (fun i j u v=>f _ _ _ _) one.1 one.2 degree
  · exact DenseTable.witness (0:C) (·+·) (·-·) (fun _=>by grind) (fun _ _=>by grind)
      (fun i j=>B.value (L i) (M j)) E (fun i=>S (L i)) (fun j=>R (M j))
      (fun i j u v=>g _ _ _ _) two.1 two.2 degree

theorem partial_bound {q t k:Nat} (N:Numbering A q) (two:2≤q) (nonpower:∀ p,Prime p→∀ d,q≠p^d)
    (B:Map A C) (L M:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E]
    (many:q<2*t) (dense:t+q.sqrt<2*k)
    (degree:∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) : Repeated B L M E :=
  partial_colored B (colors N two nonpower B) L M E many dense degree

private theorem three_prime : Prime 3 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have lt:=Nat.le_of_dvd (by decide : 0<3) hd
  by_cases zero:d=0
  · subst d;simp at hd
  · by_cases two:d=2
    · subst d;omega
    · omega

private theorem options {q r s k:Nat} (size:r*s=q) (hr:2≤r) (hs:2≤s) (small:s≤r)
    (except:q≠9) (dense:q+2<2*k) :
    (r<q∧q+s<2*k) ∨ (2*r<q∧q+3*s<3*k) := by
  by_cases two:s=2
  · subst s;rw [Nat.mul_comm r 2] at size;left;omega
  right
  have row:=Nat.mul_le_mul_left r (show 3≤s by omega)
  rw [Nat.mul_comm r 3] at row
  have sq:=Nat.mul_le_mul_right s small
  by_cases three:s=3
  · subst s;rw [Nat.mul_comm r 3] at size;omega
  by_cases four:s=4
  · subst s;rw [Nat.mul_comm r 4] at size;omega
  by_cases five:s=5
  · subst s;omega
  have large:=Nat.mul_le_mul_right s (show 6≤s by omega)
  omega

private theorem use_pattern {q r s k:Nat} (size:r*s=q) (hr:2≤r) (hs:2≤s) (small:s≤r)
    (except:q≠9) (dense:q+2<2*k) (B:Map A C) (L M:Fin q→A)
    (E:Fin q→Fin q→Prop) [DecidableRel E] (R:Fin q→Fin r) (S:Fin q→Fin s)
    (color:∀ i j u v,R i=R j→S u=S v→
      B.value (L j) (M u)-B.value (L i) (M u)=B.value (L j) (M v)-B.value (L i) (M v))
    (degree:∀ i,k≤(List.finRange q).countP (fun j=>decide (E i j))) : Repeated B L M E := by
  rcases options size hr hs small except dense with pair|triple
  · exact DenseTable.witness (0:C) (·+·) (·-·) (fun _=>by grind) (fun _ _=>by grind)
      (fun i j=>B.value (L i) (M j)) E R S color pair.1 pair.2 degree
  · obtain ⟨i,j,u,v,ij,uv,x,y,ju,jv,iu,iv⟩:=ColoredTriple.rectangle E R S triple.1 triple.2 degree
    exact DenseTable.lift (0:C) (·+·) (·-·) (fun _=>by grind) (fun _ _=>by grind)
      (fun i j=>B.value (L i) (M j)) E ij uv ju jv iu iv (color i j u v x y)

/-- In a full table, any minimum class degree above (q+2)/2 gives two
distinct common neighbors, for every additive group of non-prime-power order. -/
theorem full_colored {q k:Nat} (except:q≠9) (B:Map A C) (colored:Colored q B) (L M:Fin q→A) (E:Fin q→Fin q→Prop) [DecidableRel E]
    (dense:q+2<2*k) (degree:∀ i,k≤(List.finRange q).countP (fun j=>decide (E i j))) :
    Repeated B L M E := by
  obtain ⟨r,s,R,S,size,hr,hs,f,g⟩:=colored
  by_cases small:s≤r
  · exact use_pattern size hr hs small except dense B L M E (fun i=>R (L i)) (fun i=>S (M i))
      (fun i j u v=>f _ _ _ _) degree
  · exact use_pattern ((Nat.mul_comm s r).trans size) hs hr (by omega) except dense B L M E
      (fun i=>S (L i)) (fun i=>R (M i)) (fun i j u v=>g _ _ _ _) degree

theorem full_bound {q k:Nat} (N:Numbering A q) (two:2≤q) (nonpower:∀ p,Prime p→∀ d,q≠p^d)
    (B:Map A C) (L M:Fin q→A) (E:Fin q→Fin q→Prop) [DecidableRel E]
    (dense:q+2<2*k) (degree:∀ i,k≤(List.finRange q).countP (fun j=>decide (E i j))) :
    Repeated B L M E :=
  full_colored (nonpower 3 three_prime 2) B (colors N two nonpower B) L M E dense degree

theorem full_non_elementary {q k:Nat} (N:Numbering A q) (two:2≤q) (except:q≠9)
    (not_elementary:∀ p,Prime p→∃ x:A,mulNat p x≠0)
    (B:Map A C) (L M:Fin q→A) (E:Fin q→Fin q→Prop) [DecidableRel E]
    (dense:q+2<2*k) (degree:∀ i,k≤(List.finRange q).countP (fun j=>decide (E i j))) : Repeated B L M E :=
  full_colored except B (colors_non_elementary N two not_elementary B) L M E dense degree

#print axioms colors_of_scalar
#print axioms colors_non_elementary
#print axioms full_non_elementary
#print axioms colors
#print axioms partial_bound
#print axioms full_bound
end Ramsey552.BilinearTable
