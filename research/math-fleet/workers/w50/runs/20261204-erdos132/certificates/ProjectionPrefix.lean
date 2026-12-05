module
public import ProjectionCoordinates
public import ProjectionRepresentative
public import ProjectionRegions
public import ProjectionPlacement
public section
namespace Erdos132.Coverage.ProjectionPrefix
open Erdos132.Coverage Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProfileProjection
open Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProjectionGroup
open Erdos132.Coverage.ProjectionRepresentative Erdos132.Coverage.ProjectionRegions
open Erdos132.Coverage.ProjectionCoordinates Erdos132.Coverage.ProfileMask

@[expose] def ambient (p : Key) (parent x y : Nat) (shade : Fin 4) : Cell :=
  ⟨6,p.pair,parent,if p.pair then x else y,y,shade,0⟩

@[expose] def Static (p : Key) (l : Layout p.k) (parent : Nat) : Prop :=
  (∀ i j, l.position i=l.position j → i=j) ∧ (∀ c d, l.toRaw c=l.toRaw d → c=d) ∧
    ∀ i j, i≠j → inherited 6 parent (l.position i) (l.position j)=
      l.toRaw (inherited p.k p.base i j)

@[expose] def First (p : Key) (l : Layout p.k) (x : Nat) (shade : Fin 4) : Prop :=
  p.pair=true →
    (∀ i, digit x (l.position i).val = l.toRaw (digit p.first i.val)) ∧ shade=l.toRaw p.shade

instance (p : Key) (l : Layout p.k) (parent : Nat) : Decidable (Static p l parent) := by
  unfold Static
  infer_instance
instance (p : Key) (l : Layout p.k) (x : Nat) (shade : Fin 4) : Decidable (First p l x shade) := by
  unfold First
  infer_instance

theorem place (p : Key) (l : Layout p.k) (parent x y z : Nat) (shade : Fin 4)
    (sta : Static p l parent) (fst : First p l x shade)
    (incoming : ∀ i, digit y (l.position i).val = l.toRaw (digit z i.val)) :
    Embeds (graph (representative p z)) (graph (ambient p parent x y shade)) := by
  let small := representative p z
  let large := ambient p parent x y shade
  have injection (a b : Fin p.k) (eq : old (t:=extra large) (l.position a)=old (l.position b)) :
      a=b := by
    have e := congrArg (fun z : Fin (6+extra large) => z.val) eq
    exact sta.1 a b (Fin.ext e)
  have fi (u v : Fin (extra small)) (eq : fresh (k:=6) u=fresh v) : u=v := by
    apply Fin.ext
    have e := congrArg Fin.val eq
    change 6+u.val=6+v.val at e
    omega
  have dis (a : Fin p.k) (v : Fin (extra small)) :
      old (t:=extra large) (l.position a)≠fresh (k:=6) v := by
    intro eq
    have e := congrArg Fin.val eq
    change (l.position a).val = 6+v.val at e
    have := (l.position a).isLt
    omega
  refine ProjectionPlacement.embed (k:=p.k) (t:=extra small) (n:=size large) (graph small) (graph large)
    (symmetric small) (symmetric large) (fun i => old (l.position i)) (fun v => fresh v)
    injection fi dis l.toRaw sta.2.1 ?_ ?_ ?_
  · intro a b ne
    exact (old_edge large _ _).trans ((sta.2.2 a b ne).trans
      (congrArg l.toRaw (old_edge small a b)).symm)
  · intro a v
    apply (incoming_edge large (l.position a) v).trans
    refine Eq.trans ?_ (congrArg l.toRaw (incoming_edge small a v)).symm
    change digit (if v.val=0 then (if p.pair then x else y) else y) (l.position a).val =
      l.toRaw (digit (if v.val=0 then (if p.pair then p.first else z) else z) a.val)
    by_cases v0 : v.val=0 <;> by_cases b : p.pair=true
    · simpa only [if_pos v0,if_pos b] using (fst b).1 a
    · simpa only [if_pos v0,if_neg b] using incoming a
    · simpa only [if_neg v0] using incoming a
    · simpa only [if_neg v0] using incoming a
  · intro u v ne
    apply (mutual_edge large u v).trans
    refine Eq.trans ?_ (congrArg l.toRaw (mutual_edge small u v)).symm
    by_cases b : p.pair=true
    · exact (fst b).2
    · have hu := u.isLt
      have hv := v.isLt
      change u.val < (if p.pair then 2 else 1) at hu
      change v.val < (if p.pair then 2 else 1) at hv
      simp only [if_neg b] at hu hv
      exact (ne (Fin.ext (by omega))).elim

/-- A mask hit under a validated inherited prefix witnesses an excluded
catalogue graph in this actual extension of the six-site parent. -/
theorem forbidden_of_hit (g : Group) (goodg : good g=true) (l : Layout g.signature.k)
    (parent x : Nat) (shade : Fin 4) (y : Fin 4096)
    (sta : Static g.signature l parent) (fst : First g.signature l x shade)
    (hit : (region g l 4096 (column id 4096)).testBit y.val=true) :
    ∃ j : Catalogue.Id, ReducedExcluded.excluded j=true ∧ Embeds
      (model (Catalogue.sites j) (Catalogue.codes j)) (graph (ambient g.signature parent x y.val shade)) := by
  obtain ⟨c,_,checked,sig,agree⟩ := hit_checked g goodg l 4096 y.val id hit
  obtain ⟨ex,inside⟩ := sound c checked
  have localEmbedding : Embeds (graph c) (graph (representative g.signature (value c))) := by
    rw [←sig]
    exact embeds_representative c
  exact ⟨_,ex,compose (compose inside localEmbedding)
    (place g.signature l parent x y.val (value c) shade sta fst agree)⟩

end Erdos132.Coverage.ProjectionPrefix
#print axioms Erdos132.Coverage.ProjectionPrefix.place
#print axioms Erdos132.Coverage.ProjectionPrefix.forbidden_of_hit
