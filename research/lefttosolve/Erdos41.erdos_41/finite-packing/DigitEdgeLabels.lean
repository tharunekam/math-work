module
prelude
public import DigitEdgeCode
public import Init.Classical

@[expose] public section
namespace Erdos41.DigitEdgeCode

def sites (M : Nat) (E : Edge → Prop) (x : Nat) : Prop :=
  ∃e, E e ∧ code M e=x

private theorem map_back {α β : Type} (f : α → β) (g : β → α) (l : List α)
    (recovers : ∀a∈l,g (f a)=a) : (l.map f).map g=l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons]
    rw [recovers a (.head _),ih (fun b hb => recovers b (.tail _ hb))]

private theorem admissible_map {α β : Type} (f : α → β) (P : β → Prop) (l : List α)
    (ok : ∀a∈l,P (f a)) : ∀b∈l.map f,P b := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact ok a ha

/-- An exact transfer between lists of selected integer sites and lists of
their edge codes. Only the inverse identity on selected edges is needed. -/
theorem label_iff_edge (h M : Nat) (E : Edge → Prop) (decode : Nat → Edge)
    (recover : ∀e,E e → decode (code M e)=e) :
    OrderUnique h (sites M E) ↔ CodedUnique h M E := by
  have lift (x : Nat) (hx : sites M E x) : E (decode x) ∧ code M (decode x)=x := by
    obtain ⟨e,he,rfl⟩ := hx
    rw [recover e he]
    exact ⟨he,rfl⟩
  constructor
  · intro integer u v eu ev lu lv eq
    have covered (l : List Edge) (el : ∀e∈l,E e) : ∀x∈l.map (code M),sites M E x :=
      admissible_map _ _ l (fun e he => ⟨e,el e he,rfl⟩)
    have matchCodes := integer (u.map (code M)) (v.map (code M)) (covered u eu) (covered v ev)
      (by simpa only [List.length_map] using lu) (by simpa only [List.length_map] using lv) eq
    have matchEdges := matchCodes.map decode
    rw [map_back _ _ u (fun e he => recover e (eu e he)),
      map_back _ _ v (fun e he => recover e (ev e he))] at matchEdges
    exact matchEdges
  · intro edges u v eu ev lu lv eq
    have covered (l : List Nat) (el : ∀x∈l,sites M E x) : ∀e∈l.map decode,E e :=
      admissible_map _ _ l (fun x hx => (lift x (el x hx)).1)
    have back (l : List Nat) (el : ∀x∈l,sites M E x) : (l.map decode).map (code M)=l :=
      map_back _ _ _ (fun x hx => (lift x (el x hx)).2)
    have sumEq : ((u.map decode).map (code M)).sum=((v.map decode).map (code M)).sum := by
      rw [back u eu,back v ev]
      exact eq
    have edgePerm := edges _ _ (covered u eu) (covered v ev)
      (by simpa only [List.length_map] using lu) (by simpa only [List.length_map] using lv) sumEq
    have sitePerm := edgePerm.map (code M)
    rw [back u eu,back v ev] at sitePerm
    exact sitePerm

/-- Actual list B_h of the integer image exactly when the permitted
edges have no pair of distinct equal-margin h-bags. -/
theorem sites_iff_margins (h M K : Nat) (positive : 0<h) (separate : K*h<M) (E : Edge → Prop)
    (X Y : Nat → Prop) (bx : OrderUnique h X) (by_ : OrderUnique h Y)
    (low : ∀e, E e → e.1≤K) (left : ∀e, E e → X e.1) (right : ∀e, E e → Y e.2) :
    OrderUnique h (sites M E) ↔ MarginsUnique h E := by
  let _ : DecidablePred (sites M E) := fun _ => Classical.propDecidable _
  have scaled := Nat.mul_le_mul_left K (show 1≤h from positive)
  have single : K<M := Nat.lt_of_le_of_lt (by simpa only [Nat.mul_one] using scaled) separate
  have injective (p q : Edge) (ep : E p) (eq : E q) : code M p=code M q → p=q :=
    code_injective M p q (Nat.lt_of_le_of_lt (low p ep) single) (Nat.lt_of_le_of_lt (low q eq) single)
  let decode (x : Nat) : Edge := if existsEdge : sites M E x then existsEdge.choose else (0,0)
  have recover (e : Edge) (he : E e) : decode (code M e)=e := by
    have occurs : sites M E (code M e) := ⟨e,he,rfl⟩
    dsimp only [decode]
    rw [dif_pos occurs]
    exact injective _ _ occurs.choose_spec.1 he occurs.choose_spec.2
  exact (label_iff_edge h M E decode recover).trans
    (iff_margins h M K separate E X Y bx by_ low left right)

end Erdos41.DigitEdgeCode
#print axioms Erdos41.DigitEdgeCode.label_iff_edge
#print axioms Erdos41.DigitEdgeCode.sites_iff_margins
