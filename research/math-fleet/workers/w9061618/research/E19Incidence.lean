/-! A new line in a linear family meets each old line at most once.
Among old points with a fixed nonempty incidence signature, the new line
therefore selects at most one. Disjoint transpositions can send every such
selected point simultaneously to the chosen representative of its signature. -/
namespace E19Incidence

variable {V I : Type} (old : I → V → Prop) (selected : V → Prop)

def signature (x : V) : I → Prop := fun i => old i x

theorem unique_of_signature
    (linear : ∀ i x y, selected x → selected y → old i x → old i y → x = y)
    {x y : V} (hx : selected x) (hy : selected y)
    (same : signature old x = signature old y)
    (used : ∃ i, old i x) : x = y := by
  obtain ⟨i,hi⟩ := used
  apply linear i x y hx hy hi
  exact Eq.mp (congrFun same i) hi

private noncomputable def exchange (a b x : V) : V := by
  classical
  exact if x = a then b else if x = b then a else x

private theorem exchange_twice (a b x : V) : exchange a b (exchange a b x) = x := by
  classical
  by_cases ha : x = a
  · subst x
    by_cases ab : a = b
    · subst b; simp [exchange]
    · simp [exchange,Ne.symm ab]
  · by_cases hb : x = b
    · subst x; simp [exchange,ha]
    · simp [exchange,ha,hb]

private theorem exchange_source (a b : V) : exchange a b a = b := by
  classical
  simp [exchange]

private theorem exchange_signature {a b x : V}
    (ha : signature old a = signature old x)
    (hb : signature old b = signature old x) :
    signature old (exchange a b x) = signature old x := by
  classical
  by_cases ea : x = a
  · simpa [exchange,ea] using hb
  · by_cases eb : x = b
    · subst x
      simpa [exchange,ea] using ha
    · simp [exchange,ea,eb]

/-- The representative is prescribed only for incidence signatures that a new
line uses. Unused points, including the distinguished hole, remain fixed. -/
theorem normalize (rep : (I → Prop) → V)
    (rep_type : ∀ x : V, signature old (rep (signature old x)) = signature old x)
    (linear : ∀ i x y, selected x → selected y → old i x → old i y → x = y) :
    ∃ f : V → V,
      (∀ x, f (f x) = x) ∧
      (∀ i x, old i (f x) ↔ old i x) ∧
      (∀ x, selected x → (∃ i, old i x) → f x = rep (signature old x)) ∧
      (∀ x, (∀ i, ¬ old i x) → f x = x) := by
  classical
  let active (t : I → Prop) : Prop := ∃ x, selected x ∧ signature old x = t ∧ ∃ i, t i
  let swapAt (t : I → Prop) (x : V) : V :=
    if h : active t then exchange (Classical.choose h) (rep t) x else x
  let f (x : V) := swapAt (signature old x) x
  have invariant (x : V) : signature old (f x) = signature old x := by
    dsimp only [f,swapAt]
    split
    next h =>
      exact exchange_signature old (Classical.choose_spec h).2.1 (rep_type x)
    next => rfl
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x
    change swapAt (signature old (f x)) (swapAt (signature old x) x) = x
    rw [invariant x]
    dsimp only [swapAt]
    split
    next => exact exchange_twice _ _ _
    next => rfl
  · intro i x
    exact Iff.of_eq (congrFun (invariant x) i)
  · intro x hx used
    have h : active (signature old x) := ⟨x,hx,rfl,used⟩
    have witness := Classical.choose_spec h
    have eq : Classical.choose h = x :=
      unique_of_signature old selected linear witness.1 hx witness.2.1
        (by obtain ⟨i,hi⟩ := used; exact ⟨i,Eq.mpr (congrFun witness.2.1 i) hi⟩)
    change swapAt (signature old x) x = _
    simp only [swapAt,dif_pos h,eq,exchange_source]
  · intro x empty
    have h : ¬ active (signature old x) := by
      rintro ⟨_,_,_,i,hi⟩
      exact empty i hi
    change swapAt (signature old x) x = _
    simp only [swapAt,dif_neg h]

/-- An ordered list of distinct fresh points can be sent to any equally long
ordered list of distinct fresh points. Every point outside the two lists is
fixed. Apply this to the consecutive new indices in a census augmentation. -/
theorem align_fresh (sources targets : List V) (left : sources.Nodup)
    (right : targets.Nodup) (size : sources.length = targets.length) :
    ∃ f g : V → V, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      sources.map f = targets ∧ (∀ x, x ∉ sources → x ∉ targets → f x = x) := by
  classical
  suffices main : ∀ n, ∀ s t : List V, s.length = n → t.length = n →
      s.Nodup → t.Nodup →
      ∃ f g : V → V, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
        s.map f = t ∧ (∀ x, x ∉ s → x ∉ t → f x = x) from
    main sources.length sources targets rfl size.symm left right
  intro n
  induction n with
  | zero =>
    intro s t hs ht _ _
    have es := List.length_eq_zero_iff.mp hs
    have et := List.length_eq_zero_iff.mp ht
    subst s; subst t
    exact ⟨id,id,fun _ => rfl,fun _ => rfl,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    intro s t hs ht ns nt
    cases s with
    | nil => simp at hs
    | cons a rest =>
     cases t with
     | nil => simp at ht
     | cons b tail =>
      let swap := exchange a b
      have invol (x : V) : swap (swap x) = x := exchange_twice _ _ _
      have inj {x y : V} (e : swap x = swap y) : x = y :=
        (invol x).symm.trans ((congrArg swap e).trans (invol y))
      have swapa : swap a = b := exchange_source a b
      have nodup (l : List V) (h : l.Nodup) : (l.map swap).Nodup := by
        induction l with
        | nil => exact List.nodup_nil
        | cons x z ind =>
          obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
          apply List.nodup_cons.mpr
          refine ⟨?_,ind nd⟩
          intro mem
          obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
          exact fresh (inj eq ▸ hy)
      have bfree : b ∉ rest.map swap := by
        intro mem
        obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
        exact (List.nodup_cons.mp ns).1 (inj (eq.trans swapa.symm) ▸ hy)
      obtain ⟨u,v,vu,uv,mapped,fixed⟩ := ih (rest.map swap) tail
        (by simpa using hs) (by simpa using ht) (nodup _ (List.nodup_cons.mp ns).2)
        (List.nodup_cons.mp nt).2
      refine ⟨fun x => u (swap x),fun x => swap (v x),?_,?_,?_,?_⟩
      · intro x; exact (congrArg swap (vu (swap x))).trans (invol x)
      · intro x; exact (congrArg u (invol (v x))).trans (uv x)
      · have ub : u b = b := fixed b bfree (List.nodup_cons.mp nt).1
        rw [List.map_map] at mapped
        change u (swap a) :: rest.map (u ∘ swap) = b :: tail
        rw [swapa,ub,mapped]
      · intro x hs0 ht0
        have ea : x ≠ a := fun e => hs0 (e ▸ List.mem_cons_self)
        have eb : x ≠ b := fun e => ht0 (e ▸ List.mem_cons_self)
        have sx : swap x = x := by simp [swap,exchange,ea,eb]
        have clear : x ∉ rest.map swap := by
          intro mem
          obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
          exact hs0 (List.mem_cons_of_mem _ (inj (eq.trans sx.symm) ▸ hy))
        change u (swap x) = x
        rw [sx]
        exact fixed x clear (fun h => ht0 (List.mem_cons_of_mem _ h))

end E19Incidence
#print axioms E19Incidence.unique_of_signature
#print axioms E19Incidence.normalize
#print axioms E19Incidence.align_fresh
