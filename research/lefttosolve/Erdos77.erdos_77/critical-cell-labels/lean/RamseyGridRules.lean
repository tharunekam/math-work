import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

namespace Erdos77Rules

def Color (V : Type*) := V→V→Bool

def mono {V : Type*} {I : Type*} (g : Color V) (c : Bool) (p : I→V) :=
  ∀i j,i≠j→g (p i) (p j)=c

/-- Same row and same column retain the old factor colors. All
different-row, different-column edges use the single Boolean rule. -/
def gridRule {V W : Type*} [DecidableEq V] [DecidableEq W] (g : Color V) (h : Color W)
    (f : Bool→Bool→Bool) (p q : V×W) : Bool :=
  if p.1=q.1 then h p.2 q.2 else if p.2=q.2 then g p.1 q.1 else f (g p.1 q.1) (h p.2 q.2)

theorem classify (f : Bool→Bool→Bool) :
    (∃c,f c c=c) ∨ (∃c d,∀e,f c e=d) ∨ (∃c d,∀e,f e c=d) :=by
  cases z:f false false with
  | false => exact Or.inl ⟨false,z⟩
  | true =>
    cases o:f true true with
    | true => exact Or.inl ⟨true,o⟩
    | false =>
      cases w:f false true with
      | true => exact Or.inr (Or.inl ⟨false,true,fun e=>by cases e <;> assumption⟩)
      | false => exact Or.inr (Or.inr ⟨true,false,fun e=>by cases e <;> assumption⟩)

theorem product_mono {U V I J : Type*} [DecidableEq U] [DecidableEq V]
    (g : Color U) (h : Color V) (f : Bool→Bool→Bool) (c : Bool) (diag : f c c=c)
    (p : I↪U) (q : J↪V) (gp : mono g c p) (hq : mono h c q) :
    ∃e : I×J↪U×V,mono (gridRule g h f) c e :=by
  let e : I×J↪U×V := ⟨fun z=>(p z.1,q z.2),fun a b eq=>Prod.ext
    (p.injective (congrArg Prod.fst eq)) (q.injective (congrArg Prod.snd eq))⟩
  refine ⟨e,?_⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ distinct
  change (if p i=p i' then h (q j) (q j') else if q j=q j' then g (p i) (p i') else f (g (p i) (p i')) (h (q j) (q j'))) = c
  by_cases first:i=i'
  · subst i'
    rw [if_pos rfl]
    exact hq j j' (fun eq=>distinct (Prod.ext rfl eq))
  · rw [if_neg (fun eq=>first (p.injective eq))]
    by_cases second:j=j'
    · subst j';rw [if_pos rfl];exact gp i i' first
    · rw [if_neg (fun eq=>second (q.injective eq)),gp i i' first,hq j j' second,diag]

/-- One fixed row of the truth table suffices. Each row uses an
independent, disjoint clique of the opposite factor. -/
theorem rows_mono {U V I J : Type*} [DecidableEq U] [DecidableEq V]
    (g : Color U) (h : Color V) (f : Bool→Bool→Bool) (c d : Bool) (constant : ∀e,f c e=d)
    (p : I↪U) (q : I×J↪V) (gp : mono g c p)
    (hq : ∀i,mono h d (fun j=>q (i,j))) :
    ∃e : I×J↪U×V,mono (gridRule g h f) d e :=by
  let e : I×J↪U×V := ⟨fun z=>(p z.1,q z),fun _ _ eq=>q.injective (congrArg Prod.snd eq)⟩
  refine ⟨e,?_⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ different
  change (if p i=p i' then h (q (i,j)) (q (i',j')) else if q (i,j)=q (i',j') then g (p i) (p i') else f (g (p i) (p i')) (h (q (i,j)) (q (i',j')))) = d
  by_cases first:i=i'
  · subst i';rw [if_pos rfl]
    exact hq i j j' (fun eq=>different (Prod.ext rfl eq))
  · rw [if_neg (fun eq=>first (p.injective eq)),if_neg (fun eq=>different (q.injective eq)),
      gp i i' first,constant]

theorem cols_mono {U V I J : Type*} [DecidableEq U] [DecidableEq V]
    (g : Color U) (h : Color V) (f : Bool→Bool→Bool) (c d : Bool) (constant : ∀e,f e c=d)
    (p : I↪V) (q : I×J↪U) (hp : mono h c p)
    (gq : ∀i,mono g d (fun j=>q (i,j))) :
    ∃e : I×J↪U×V,mono (gridRule g h f) d e :=by
  let e : I×J↪U×V := ⟨fun z=>(q z,p z.1),fun _ _ eq=>q.injective (congrArg Prod.fst eq)⟩
  refine ⟨e,?_⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ different
  change (if q (i,j)=q (i',j') then h (p i) (p i') else if p i=p i' then g (q (i,j)) (q (i',j')) else f (g (q (i,j)) (q (i',j'))) (h (p i) (p i'))) = d
  rw [if_neg (fun eq=>different (q.injective eq))]
  by_cases first:i=i'
  · subst i';rw [if_pos rfl]
    exact gq i j j' (fun eq=>different (Prod.ext rfl eq))
  · rw [if_neg (fun eq=>first (p.injective eq)),hp i i' first,constant]

/-- For arbitrary factor vertex sets, three elementary ingredients
force a monochromatic m-by-r pattern for every one of the 16 rules. -/
theorem all_rules {U V : Type*} [DecidableEq U] [DecidableEq V]
    (g : Color U) (h : Color V) (m r : ℕ)
    (topG : ∀c,∃p : Fin m↪U,mono g c p) (topH : ∀c,∃p : Fin m↪V,mono h c p)
    (oneH : ∀c,∃p : Fin r↪V,mono h c p)
    (packG : ∀c,∃q : Fin m×Fin r↪U,∀i,mono g c (fun j=>q (i,j)))
    (packH : ∀c,∃q : Fin m×Fin r↪V,∀i,mono h c (fun j=>q (i,j)))
    (f : Bool→Bool→Bool) :
    ∃c,∃e : Fin m×Fin r↪U×V,mono (gridRule g h f) c e :=by
  rcases classify f with ⟨c,dc⟩|⟨c,d,row⟩|⟨c,d,col⟩
  · obtain ⟨u,ug⟩:=topG c
    obtain ⟨v,vh⟩:=oneH c
    exact ⟨c,product_mono g h f c dc u v ug vh⟩
  · obtain ⟨u,ug⟩:=topG c
    obtain ⟨v,vh⟩:=packH d
    exact ⟨d,rows_mono g h f c d row u v ug vh⟩
  · obtain ⟨v,vh⟩:=topH c
    obtain ⟨u,ug⟩:=packG d
    exact ⟨d,cols_mono g h f c d col v u vh ug⟩

end Erdos77Rules

#print axioms Erdos77Rules.classify
#print axioms Erdos77Rules.product_mono
#print axioms Erdos77Rules.rows_mono
#print axioms Erdos77Rules.cols_mono
#print axioms Erdos77Rules.all_rules
