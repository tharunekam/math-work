import CloudContraction

namespace Ramsey552.CoreParity
open Ramsey552.RestoreComponent Ramsey552.CloudContraction

/-- Ordered lists of tokens over a surviving original vertex. -/
structure Fibres {I : Type} (P Q L : I → Type) where
  ports : ∀ i, List (P i)
  dummies : ∀ i, List (Q i)
  leaves : ∀ i, List (L i)
  hasPort : ∀ i, ∀ p, p ∈ ports i
  hasDummy : ∀ i, ∀ q, q ∈ dummies i
  hasLeaf : ∀ i, ∀ r, r ∈ leaves i
  portsUnique : ∀ i, (ports i).Nodup
  dummiesUnique : ∀ i, (dummies i).Nodup
  leavesUnique : ∀ i, (leaves i).Nodup

variable {I : Type} {P Q L : I → Type}

def localTokens (F : Fibres P Q L) (i : I) : List (Token (P i) (Q i) (L i)) :=
  ((F.ports i).map Token.port ++ (F.dummies i).map Token.dummy) ++ (F.leaves i).map Token.leaf

def tokensOver (F : Fibres P Q L) (K : List I) : List (Vertex P Q L) :=
  K.flatMap (fun i => (localTokens F i).map (Sigma.mk i))

private theorem localComplete (F : Fibres P Q L) {i : I} (x : Token (P i) (Q i) (L i)) :
    x ∈ localTokens F i := by
  unfold localTokens
  cases x with
  | port p => exact List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨p,F.hasPort i p,rfl⟩))))
  | dummy q => exact List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨q,F.hasDummy i q,rfl⟩))))
  | leaf r => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r,F.hasLeaf i r,rfl⟩))


private theorem uniqueMap {A B : Type} (f : A → B) (inj : ∀ a b, f a = f b → a = b)
    (xs : List A) (h : xs.Nodup) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact h.imp (fun {a b} hab eq => hab (inj a b eq))

private theorem localUnique (F : Fibres P Q L) (i : I) : (localTokens F i).Nodup := by
  unfold localTokens
  apply List.nodup_append.mpr
  constructor
  · apply List.nodup_append.mpr
    refine ⟨uniqueMap _ (by intro a b h; cases h; rfl) _ (F.portsUnique i),
      uniqueMap _ (by intro a b h; cases h; rfl) _ (F.dummiesUnique i), ?_⟩
    intro a ha b hb eq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
    cases eq
  · constructor
    · exact uniqueMap _ (by intro a b h; cases h; rfl) _ (F.leavesUnique i)
    · intro a ha b hb eq
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with hp | hq
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hp
        cases eq
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hq
        cases eq

/-- No cloud token is counted twice when the base vertices are enumerated
without duplication. -/
theorem tokensUnique (F : Fibres P Q L) (K : List I) (h : K.Nodup) :
    (tokensOver F K).Nodup := by
  unfold tokensOver
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact uniqueMap _ (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2) _ (localUnique F i)
  · apply h.imp
    intro i j hij x hx y hy eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact hij (congrArg Sigma.fst eq)

theorem memTokensOver (F : Fibres P Q L) (x : Vertex P Q L) (K : List I) :
    x ∈ tokensOver F K ↔ x.1 ∈ K := by
  constructor
  · intro h
    obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp h
    obtain ⟨w,_,hw⟩ := List.mem_map.mp hq
    rw [← hw]; exact hi
  · intro h
    exact List.mem_flatMap.mpr ⟨x.1,h,List.mem_map.mpr ⟨x.2,localComplete F x.2,rfl⟩⟩

/-- Enumerating the original base component enumerates precisely the
vertices reachable from a designated surviving gadget token. -/
theorem actualComponent (F : Fibres P Q L) (port : ∀ i, P i) (dummy : ∀ i, Q i)
    (attach : ∀ i, L i → P i) (cross : ∀ i j, P i → P j → Prop)
    (x y : Vertex P Q L) (K : List I)
    (component : ∀ i, i ∈ K ↔ Walk (fun a b => ∃ p q, cross a b p q) x.1 i) :
    y ∈ tokensOver F K ↔ Walk (CoreEdge (Q:=Q) attach cross) x y := by
  exact (memTokensOver F y K).trans ((component y.1).trans
    (normalizedCoreReachability port dummy attach cross x y).symm)

private theorem localLength (F : Fibres P Q L) (i : I) :
    (localTokens F i).length = (F.ports i).length + (F.dummies i).length + (F.leaves i).length := by
  simp [localTokens, Nat.add_assoc]

/-- In a genuine U component the typed token enumeration has parity even
or odd according to f(K) plus the number of pendant T--U half-edges. -/
theorem componentParity (F : Fibres P Q L) (f : I → Nat)
    (dummies : ∀ i, (F.dummies i).length + f i = (F.ports i).length) (K : List I) :
    (tokensOver F K).length % 2 =
      (K.map (fun i => f i + (F.leaves i).length)).sum % 2 := by
  induction K with
  | nil => rfl
  | cons i ks ih =>
    have localSize := localLength F i
    have demand := dummies i
    change (((localTokens F i).map (Sigma.mk i)) ++ tokensOver F ks).length % 2 = _
    simp only [List.length_append,List.length_map,List.map_cons,List.sum_cons]
    omega

#print axioms tokensUnique
#print axioms memTokensOver
#print axioms actualComponent
#print axioms componentParity
end Ramsey552.CoreParity
