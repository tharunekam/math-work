import CoreIndependentArc

namespace VegaColumns

private instance (a b : Nat) : Decidable (exterior a b) := by unfold exterior; infer_instance

def inFamily {d : Nat} (C : List (Fin (3*d-1))) (E : List (Fin 8)) : Vertex d → Prop
  | .inl p => p∈C
  | .inr t => t∈E

def fullIndependent {d : Nat} (C : List (Fin (3*d-1))) (E : List (Fin 8)) : Prop :=
  ∀ x, inFamily C E x → ∀ y, inFamily C E y → ¬registeredAdj d x y

private def evens : List (Fin 8) := [0,2,4,7]
private def odds : List (Fin 8) := [1,3,5,6]
private def one (block : Nat) : Fin 8 := if block=0 then 3 else if block=1 then 1 else 5
private def zero (block : Nat) : Fin 8 := if block=0 then 0 else if block=1 then 4 else 2
private def band (d p : Nat) := if p<d then 0 else if p<2*d then 1 else 2
private theorem odd_hit (d p : Nat) : cross d p (one (band d p)).val ∧ one (band d p)∈odds := by
  by_cases h : p<d <;> by_cases k : p<2*d <;> simp [cross, one, band, odds, h, k] <;> omega
private theorem even_hit (d p : Nat) : cross d p (zero (band d p)).val ∧ zero (band d p)∈evens := by
  by_cases h : p<d <;> by_cases k : p<2*d <;> simp [cross, zero, band, evens, h, k] <;> omega
private theorem odd_support : ∀ t : Fin 8, ¬ exterior 6 t.val → t∈odds := by decide
private theorem even_support : ∀ t : Fin 8, ¬ exterior 7 t.val → t∈evens := by decide
private theorem hex_pair : ∀ x y : Fin 8, x.val<6 → y.val<6 → x.val/2=y.val/2 →
    ¬exterior x.val y.val → x=y := by decide
private theorem hex_small : ∀ t : Fin 8, t≠6 → t≠7 → t.val<6 := by decide

private theorem proper_subset_bound (E support : List (Fin 8)) (hd : E.Nodup)
    (hs : support.length=4) (sub : E ⊆ support) (t : Fin 8) (ht : t∈support) (missing : t∉E) :
    E.length ≤ 3 := by
  have small : E ⊆ support.erase t := by
    intro x hx
    have ne : x≠t := by intro e; exact missing (e ▸ hx)
    exact (List.mem_erase_of_ne ne).mpr (sub hx)
  have h := hd.length_le_of_subset small
  simpa [List.length_erase_of_mem ht,hs] using h

private theorem hex_bound (E : List (Fin 8)) (hn : E.Nodup) (noSix : (6 : Fin 8)∉E)
    (noSeven : (7 : Fin 8)∉E) (ind : ∀ x∈E, ∀ y∈E, ¬exterior x.val y.val) : E.length ≤ 3 := by
  have hex (x : Fin 8) (hx : x∈E) : x.val<6 :=
    hex_small x (fun eq => noSix (eq ▸ hx)) (fun eq => noSeven (eq ▸ hx))
  let f (x : Fin 8) := x.val/2
  have nd : (E.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply hn.imp_of_mem
    intro x y hx hy ne e
    exact ne (hex_pair x y (hex x hx) (hex y hy) e (ind x hx y hy))
  have sub : E.map f ⊆ List.range 3 := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    apply List.mem_range.mpr
    have bound := hex x hx
    change x.val/2<3
    omega
  simpa using nd.length_le_of_subset sub

private theorem exterior_sizes {d : Nat} (C : List (Fin (3*d-1))) (E : List (Fin 8))
    (hn : E.Nodup) (ind : fullIndependent C E) :
    E.length≤4 ∧ ∀ p∈C, E.length≤3 := by
  have outer (x : Fin 8) (hx : x∈E) (y : Fin 8) (hy : y∈E) : ¬ exterior x.val y.val := by
    intro e
    exact ind (.inr x) hx (.inr y) hy ((registered_agreement _ _ _).mpr e)
  have mixed (p : Fin (3*d-1)) (hp : p∈C) (t : Fin 8) (e : cross d p.val t.val) : t∉E := by
    intro ht
    exact ind (.inl p) hp (.inr t) ht ((registered_agreement _ _ _).mpr e)
  by_cases a : (6 : Fin 8)∈E
  · have sub : E ⊆ odds := fun _ ht => odd_support _ (outer 6 a _ ht)
    refine ⟨hn.length_le_of_subset sub,?_⟩
    intro p hp
    obtain ⟨edge,mem⟩ := odd_hit d p.val
    exact proper_subset_bound E odds hn rfl sub _ mem (mixed p hp _ edge)
  · by_cases b : (7 : Fin 8)∈E
    · have sub : E ⊆ evens := fun _ ht => even_support _ (outer 7 b _ ht)
      refine ⟨hn.length_le_of_subset sub,?_⟩
      intro p hp
      obtain ⟨edge,mem⟩ := even_hit d p.val
      exact proper_subset_bound E evens hn rfl sub _ mem (mixed p hp _ edge)
    · have small := hex_bound E hn a b outer
      exact ⟨by omega, fun _ _ => small⟩

theorem full_independent_cardinality {d : Nat} (hd : 2≤d)
    (C : List (Fin (3*d-1))) (E : List (Fin 8)) (hc : C.Nodup) (he : E.Nodup)
    (ind : fullIndependent C E) : C.length+E.length≤d+3 := by
  obtain ⟨bound,withCore⟩ := exterior_sizes C E he ind
  have ci : coreIndependent C := by
    intro p hp q hq edge
    exact ind (.inl p) hp (.inl q) hq ((registered_agreement _ _ _).mpr edge)
  have small := independent_core_cardinality hd C hc ci
  cases C with
  | nil => simp; omega
  | cons p ps =>
    have := withCore p (by simp)
    omega

private def packing : List (Fin 8) := [1,5,6]
private theorem packing_ok : ∀ t∈packing, ∀ u∈packing, ¬exterior t.val u.val := by decide
private theorem packing_avoids : ∀ t∈packing, t.val≠0 ∧ t.val≠3 := by decide

theorem full_independence_number {d : Nat} (hd : 2≤d) :
    (∃ C : List (Fin (3*d-1)), ∃ E : List (Fin 8),
      C.Nodup ∧ E.Nodup ∧ fullIndependent C E ∧ C.length+E.length=d+3) ∧
    (∀ C : List (Fin (3*d-1)), ∀ E : List (Fin 8),
      C.Nodup → E.Nodup → fullIndependent C E → C.length+E.length≤d+3) := by
  constructor
  · let lift (i : Fin d) : Fin (3*d-1) := ⟨i.val,by have := i.isLt; omega⟩
    let C := (List.finRange d).map lift
    have coreBound (p : Fin (3*d-1)) (hp : p∈C) : p.val<d := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact i.isLt
    have ci : coreIndependent C := by
      apply interval_core_independent (⟨0,by omega⟩ : Fin (3*d-1))
      intro p hp
      simpa [arcGap] using coreBound p hp
    have nd : C.Nodup := by
      apply List.pairwise_map.mpr
      exact (List.nodup_finRange d).imp (fun ne e => ne (Fin.ext (congrArg (fun q : Fin (3*d-1) => q.val) e)))
    have mixed (p : Fin (3*d-1)) (hp : p∈C) (t : Fin 8) (ht : t∈packing) : ¬cross d p.val t.val := by
      have h := coreBound p hp
      obtain ⟨t0,t3⟩ := packing_avoids t ht
      unfold cross
      omega
    refine ⟨C,packing,nd,by decide,?_,by simp [C,packing]⟩
    intro x hx y hy reg
    have edge := (registered_agreement _ _ _).mp reg
    cases x with
    | inl p =>
      cases y with
      | inl q => exact ci p hx q hy edge
      | inr t => exact mixed p hx t hy edge
    | inr t =>
      cases y with
      | inl q => exact mixed q hy t hx edge
      | inr u => exact packing_ok t hx u hy edge
  · exact full_independent_cardinality hd

end VegaColumns
#print axioms VegaColumns.full_independent_cardinality
#print axioms VegaColumns.full_independence_number
