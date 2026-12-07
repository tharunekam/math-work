import W868Draft.ContiguousBlocks

namespace W868.CriticalBlocks

open W868.SatProfiles

private def run (i : Fin 4) (size marked : Nat) : List (Fin 4 × Bool) :=
  List.replicate marked (i,true) ++ List.replicate (size-marked) (i,false)

private def body (p : Profile) : List (Fin 4 × Bool) :=
  let (a,b,c,d) := p.1
  let (i,j,k,l) := p.2
  run 0 a i ++ run 1 b j ++ run 2 c k ++ run 3 d l

/-- The numerical generator's explicit class/neighbor tags, in vertex order. -/
def profileWord (p : Profile) : List BlockTag := none :: (body p).map some

private def recolor (p : Equiv.Perm (Fin 4)) (j : BlockTag) : BlockTag :=
  j.map fun x => (p x.1,x.2)

private def profileOf (size : BlockTag → Nat) (p : Equiv.Perm (Fin 4)) : Profile :=
  (fourVector (fun i => size (some (p i,true)) + size (some (p i,false))),
    fourVector (fun i => size (some (p i,true))))

private theorem profile_labels (size : BlockTag → Nat) (p : Equiv.Perm (Fin 4))
    (one : size none = 1) :
    blockWord size p = (profileWord (profileOf size p)).map (recolor p) := by
  change ([none,some (p 0,true),some (p 0,false),some (p 1,true),some (p 1,false),
    some (p 2,true),some (p 2,false),some (p 3,true),some (p 3,false)] : List BlockTag).flatMap
      (fun j => List.replicate (size j) j) = _
  simp [profileWord,profileOf,body,run,fourVector,recolor,one,List.map_append,List.append_assoc]

private theorem index_of_center (p : Profile) (i : Nat) (h : (profileWord p)[i]? = some none) :
    i=0 := by
  cases i with
  | zero => rfl
  | succ i =>
    change ((body p).map some)[i]? = some none at h
    rw [List.getElem?_map] at h
    cases b : (body p)[i]? <;> simp [b] at h

/-- The positive and negative unit literals fixed in a structured SAT case.
Vertices outside the word, two centers, or different noncentral colors impose
no entry in the map. -/
def prescribed (p : Profile) (x y : Nat) : Option Bool :=
  match (profileWord p)[x]?, (profileWord p)[y]? with
  | some none, some (some (_,b)) => some b
  | some (some (_,b)), some none => some b
  | some (some (i,_)), some (some (j,_)) => if i=j then some false else none
  | _, _ => none

private theorem fixed_entries {V : Type*} {n : Nat} (G : SimpleGraph V) (v : V)
    (f : Fin n → V) (p : Profile)
    (center : ∀ x : Fin n, (profileWord p)[x.val]? = some none → f x = v)
    (marks : ∀ (x : Fin n) (i : Fin 4) (b : Bool),
      (profileWord p)[x.val]? = some (some (i,b)) → (G.Adj v (f x) ↔ b=true))
    (indep : ∀ (x y : Fin n) (i : Fin 4) (a b : Bool),
      (profileWord p)[x.val]? = some (some (i,a)) →
      (profileWord p)[y.val]? = some (some (i,b)) → ¬ G.Adj (f x) (f y)) :
    ∀ (x y : Fin n) (b : Bool), prescribed p x.val y.val = some b →
      (G.Adj (f x) (f y) ↔ b=true) := by
  intro x y b fixed
  cases hx : (profileWord p)[x.val]? with
  | none => simp [prescribed,hx] at fixed
  | some left =>
    cases hy : (profileWord p)[y.val]? with
    | none => cases left <;> simp [prescribed,hx,hy] at fixed
    | some right =>
      cases left with
      | none =>
        cases right with
        | none => simp [prescribed,hx,hy] at fixed
        | some right =>
          obtain ⟨j,d⟩ := right
          have equal : d=b := by simpa [prescribed,hx,hy] using fixed
          rw [←equal,center x hx]
          exact marks y j d hy
      | some left =>
        obtain ⟨i,a⟩ := left
        cases right with
        | none =>
          have equal : a=b := by simpa [prescribed,hx,hy] using fixed
          rw [←equal,center y hy]
          exact ⟨fun e => (marks x i a hx).mp e.symm,fun h => ((marks x i a hx).mpr h).symm⟩
        | some right =>
          obtain ⟨j,d⟩ := right
          by_cases same : i=j
          · subst j
            have equal : false=b := by simpa [prescribed,hx,hy] using fixed
            rw [←equal]
            simp [indep x y i a d hx hy]
          · simp [prescribed,hx,hy,same] at fixed

/-- Select an actual registered profile and a numbering satisfying the exact
prescribed unit literals used by the Python graph encoder. -/
theorem registered_fixed_entries {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (c : V → Fin 4)
    (off : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (seen : ∀ i : Fin 4, ∃ y, G.Adj v y ∧ c y = i)
    (order : Fintype.card V = 11 ∨ Fintype.card V = 12 ∨ Fintype.card V = 13)
    (budget : Fintype.card V * Nat.card (G.neighborSet v) ≤ 56) :
    ∃ (p : Profile) (f : Fin (Fintype.card V) ≃ V), p ∈ registry (Fintype.card V) ∧
      (∀ i : Fin (Fintype.card V), i.val = 0 → f i = v) ∧
      ∀ (x y : Fin (Fintype.card V)) (b : Bool), prescribed p x.val y.val = some b →
        (G.Adj (f x) (f y) ↔ b=true) := by
  obtain ⟨size,perm,f,listed,one,atZero,marks,indep⟩ :=
    normalized_contiguous_registry G v c off seen order budget
  let p := profileOf size perm
  have lift (i : Nat) (t : BlockTag) (h : (profileWord p)[i]? = some t) :
      (blockWord size perm)[i]? = some (recolor perm t) := by
    rw [profile_labels size perm one, List.getElem?_map, h]
    rfl
  refine ⟨p,f,listed,atZero,fixed_entries G v f p ?_ ?_ ?_⟩
  · exact fun x h => atZero x (index_of_center p _ h)
  · exact fun x i b h => (marks x i b (lift _ _ h)).2.2
  · exact fun x y i a b h₁ h₂ => indep x y i a b (lift _ _ h₁) (lift _ _ h₂)

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.registered_fixed_entries
