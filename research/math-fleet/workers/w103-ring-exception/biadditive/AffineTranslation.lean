import BilinearSchedule

/-! Arbitrary additive row and column offsets preserve the rectangular
repeated-neighbor obstruction. The two offsets need not agree. -/
namespace Ramsey552.AffineTranslation
open Lean.Grind PrincipalColors BilinearTable

def Witness {C:Type v} [IntModule C] {t:Nat} (T:Fin t→Fin t→C) (E:Fin t→Fin t→Prop):Prop :=
  ∃ x y z w:DenseTable.Vertex t C,x≠y ∧ z≠w ∧ DenseTable.Adj (·+·) T E x z ∧
    DenseTable.Adj (·+·) T E y z ∧ DenseTable.Adj (·+·) T E x w ∧ DenseTable.Adj (·+·) T E y w

def translate {C:Type v} [IntModule C] {t:Nat} (T:Fin t→Fin t→C) (r s:Fin t→C) (i j:Fin t):C :=
  T i j+r i+s j

private def move {C:Type v} [IntModule C] {t:Nat} (r:Fin t→C) (x:DenseTable.Vertex t C):
    DenseTable.Vertex t C := (x.1,x.2+r x.1)

private theorem inj {C:Type v} [IntModule C] {t:Nat} (r:Fin t→C) {x y:DenseTable.Vertex t C}
    (eq:move r x=move r y):x=y := by
  have fst:=congrArg (fun v:DenseTable.Vertex t C=>v.1) eq
  change x.1=y.1 at fst
  refine Prod.ext fst ?_
  have snd:=congrArg Prod.snd eq
  change x.2+r x.1=y.2+r y.1 at snd
  rw [fst] at snd;grind

private theorem adjacent {C:Type v} [IntModule C] {t:Nat} (T:Fin t→Fin t→C) (E:Fin t→Fin t→Prop)
    (r s:Fin t→C) {x z:DenseTable.Vertex t C} (h:DenseTable.Adj (·+·) T E x z):
    DenseTable.Adj (·+·) (translate T r s) E (move r x) (move s z) := by
  refine ⟨h.1,?_⟩
  have eq:=h.2
  change x.2+z.2=T x.1 z.1 at eq
  change x.2+r x.1+(z.2+s z.1)=T x.1 z.1+r x.1+s z.1
  grind

theorem preserve {C:Type v} [IntModule C] {t:Nat} (T:Fin t→Fin t→C) (E:Fin t→Fin t→Prop)
    (r s:Fin t→C) (h:Witness T E): Witness (translate T r s) E := by
  obtain ⟨x,y,z,w,xy,zw,xz,yz,xw,yw⟩:=h
  exact ⟨move r x,move r y,move s z,move s w,fun eq=>xy (inj r eq),fun eq=>zw (inj s eq),
    adjacent T E r s xz,adjacent T E r s yz,adjacent T E r s xw,adjacent T E r s yw⟩

theorem iff_repeated {C:Type v} [IntModule C] {t:Nat} (T:Fin t→Fin t→C) (E:Fin t→Fin t→Prop)
    (r s:Fin t→C):Witness (translate T r s) E ↔ Witness T E := by
  refine ⟨?_,preserve T E r s⟩
  intro h
  have recovered:translate (translate T r s) (fun i=> -r i) (fun j=> -s j)=T := by
    funext i j;unfold translate;grind
  exact recovered ▸ preserve (translate T r s) E (fun i=> -r i) (fun j=> -s j) h

theorem uncovered (a b c K:Nat):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t:Nat) (A:Type u) (C:Type v)
      [IntModule A] [IntModule C] (_N:Numbering A q), (k+c+1)^2≤n → n<(k+c+3)^2 →
      (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      ∀ (B:Map A C) (L M:Fin t→A) (r s:Fin t→C) (E:Fin t→Fin t→Prop) [DecidableRel E],
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) →
      Witness (translate (fun i j=>B.value (L i) (M j)) r s) E := by
  obtain ⟨k,large,two,even,all⟩:=BilinearSchedule.uncovered.{u,v} a b c K
  refine ⟨k,large,two,even,?_⟩
  intro n q t A C _ _ N lo hi start stop kt tq B L M r s E _ degree
  exact preserve _ E r s (all n q t A C N lo hi start stop kt tq B L M E degree)

#print axioms iff_repeated
#print axioms uncovered
end Ramsey552.AffineTranslation
