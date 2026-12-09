import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

namespace E19Select

/-- An incidence signature and the chosen representative point. -/
abbrev Site := Nat × Nat

def disjointFrom (used : Nat) : List Site → Prop
  | [] => True
  | a :: rest => a.1 &&& used = 0 ∧ disjointFrom (a.1 ||| used) rest

def select (used : Nat) : List Site → List (List Site)
  | [] => [[]]
  | a :: rest =>
    select used rest ++
      (if a.1 &&& used = 0 then (select (a.1 ||| used) rest).map (a :: ·) else [])

/-- The bit-mask pruning visits precisely the order-preserving selections that
meet each previously present line in at most one representative. -/
theorem select_spec (available chosen : List Site) (used : Nat) :
    chosen ∈ select used available ↔ chosen.Sublist available ∧ disjointFrom used chosen := by
  induction available generalizing chosen used with
  | nil =>
    cases chosen <;> simp [select,disjointFrom]
  | cons a rest ih =>
    rw [select,List.mem_append,List.sublist_cons_iff]
    by_cases free : a.1 &&& used = 0
    · rw [if_pos free,List.mem_map]
      constructor
      · rintro (old | ⟨s,hs,rfl⟩)
        · obtain ⟨sub,h⟩ := (ih _ _).mp old
          exact ⟨Or.inl sub,h⟩
        · obtain ⟨sub,h⟩ := (ih _ _).mp hs
          exact ⟨Or.inr ⟨s,rfl,sub⟩,free,h⟩
      · rintro ⟨old | ⟨s,rfl,sub⟩,h⟩
        · exact Or.inl ((ih _ _).mpr ⟨old,h⟩)
        · exact Or.inr ⟨s,(ih _ _).mpr ⟨sub,h.2⟩,rfl⟩
    · rw [if_neg free]
      simp only [List.not_mem_nil,or_false]
      constructor
      · intro h
        obtain ⟨sub,h⟩ := (ih _ _).mp h
        exact ⟨Or.inl sub,h⟩
      · rintro ⟨sub | ⟨s,rfl,_⟩,h⟩
        · exact (ih _ _).mpr ⟨sub,h⟩
        · exact False.elim (free h.1)

def oldMask (chosen : List Site) : Nat := chosen.foldl (fun m s => m ||| (1 <<< s.2)) 0

def withFresh (width size : Nat) (chosen : List Site) : Nat :=
  oldMask chosen ||| ((2 ^ (size - chosen.length) - 1) <<< width)

def extensions (available : List Site) (width minimum cost : Nat) : List Nat :=
  (select 0 available).flatMap fun chosen =>
    ((List.range 6).filter (fun size => decide
      (minimum ≤ size ∧ chosen.length ≤ size ∧ width + (size - chosen.length) ≤ 12 ∧
       cost + (size * (size - 1) / 2 - 1) ≤ 23))).map fun size => withFresh width size chosen

theorem extensions_spec (xs : List Site) (width minimum cost m : Nat) :
    m ∈ extensions xs width minimum cost ↔
    ∃ chosen : List Site, chosen.Sublist xs ∧ disjointFrom 0 chosen ∧
      ∃ size < 6, minimum ≤ size ∧ chosen.length ≤ size ∧ width + (size - chosen.length) ≤ 12 ∧
        cost + (size * (size - 1) / 2 - 1) ≤ 23 ∧ withFresh width size chosen = m := by
  simp only [extensions,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq,select_spec]
  constructor
  · rintro ⟨s,⟨hs,hd⟩,n,⟨hn,k,lo,w,c⟩,eq⟩
    exact ⟨s,hs,hd,n,hn,k,lo,w,c,eq⟩
  · rintro ⟨s,hs,hd,n,hn,k,lo,w,c,eq⟩
    exact ⟨s,⟨hs,hd⟩,n,⟨hn,k,lo,w,c⟩,eq⟩

end E19Select

namespace E19FreshMask
open E19Select

private theorem fold_sites (xs : List Site) (acc x : Nat) :
    (xs.foldl (fun m a => m ||| (1 <<< a.2)) acc).testBit x = true ↔
      acc.testBit x = true ∨ x ∈ xs.map Prod.snd := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true_iff,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow,List.map_cons,List.mem_cons]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ((old | atHead) | rest)
      · exact Or.inl old
      · exact Or.inr (Or.inl atHead.symm)
      · exact Or.inr (Or.inr rest)
    · rintro (old | atHead | rest)
      · exact Or.inl (Or.inl old)
      · exact Or.inl (Or.inr atHead.symm)
      · exact Or.inr rest

theorem old_spec (chosen : List Site) (x : Nat) :
    (oldMask chosen).testBit x = true ↔ x ∈ chosen.map Prod.snd := by
  simpa only [oldMask,Nat.zero_testBit,Bool.false_eq_true,false_or] using fold_sites chosen 0 x

/-- The generated mask records exactly the selected occupied representatives
and the consecutive fresh vertices, including the empty fresh interval. -/
theorem withFresh_spec (width size : Nat) (chosen : List Site) (x : Nat) :
    (withFresh width size chosen).testBit x = true ↔
      x ∈ chosen.map Prod.snd ∨ (width ≤ x ∧ x < width + (size - chosen.length)) := by
  rw [withFresh,Nat.testBit_or,Bool.or_eq_true_iff,old_spec,Nat.testBit_shiftLeft,
    Bool.and_eq_true_iff,Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨lo,by omega⟩
  · rintro ⟨lo,hi⟩
    exact ⟨lo,by omega⟩

/-- If the point bijection sends a new block to the prescribed representatives
and initial interval of unused points, reconstruction gives exactly the census
candidate for this selection, bit for bit. -/
theorem exact_candidate (mask width size : Nat) (chosen : List Site)
    (normalized : ∀ x, mask.testBit x = true ↔
       x ∈ chosen.map Prod.snd ∨ (width ≤ x ∧ x < width + (size - chosen.length))) :
    mask = withFresh width size chosen := by
  exact Nat.eq_of_testBit_eq (fun x => Bool.eq_iff_iff.mpr
    ((normalized x).trans (withFresh_spec width size chosen x).symm))

end E19FreshMask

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

/-- Normalize the entire new line in one permutation. Its image consists
exactly of occupied signature representatives and the prescribed fresh points.
A distinguished unused point outside the selected fresh points is fixed. -/
theorem normalize_extension (rep : (I → Prop) → V)
    (rep_type : ∀ x : V, signature old (rep (signature old x)) = signature old x)
    (linear : ∀ i x y, selected x → selected y → old i x → old i y → x = y)
    (fresh target : List V) (src_nd : fresh.Nodup) (dst_nd : target.Nodup)
    (len : fresh.length = target.length)
    (src_exact : ∀ x, x ∈ fresh ↔ selected x ∧ ∀ i, ¬old i x)
    (dst_empty : ∀ x ∈ target, ∀ i, ¬old i x) :
    ∃ f g : V → V, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ i x, old i (f x) ↔ old i x) ∧
      (∀ y, (∃ x, selected x ∧ f x = y) ↔
        (∃ x, selected x ∧ (∃ i, old i x) ∧ rep (signature old x) = y) ∨ y ∈ target) ∧
      (∀ x, (∀ i, ¬ old i x) → x ∉ fresh → x ∉ target → f x = x) := by
  classical
  obtain ⟨p,pp,preserve,marked,inert⟩ := normalize old selected rep rep_type linear
  obtain ⟨q,r,rq,qr,onto,outside⟩ := align_fresh fresh target src_nd dst_nd len
  have qfix (x : V) (present : ∃ i, old i x) : q x = x := by
    obtain ⟨i,hi⟩ := present
    exact outside x (fun h => (src_exact x).mp h |>.2 i hi) (fun h => dst_empty x h i hi)
  have qinject {x y : V} (e : q x = q y) : x = y :=
    (rq x).symm.trans ((congrArg r e).trans (rq y))
  have qpreserve (i : I) (x : V) : old i (q x) ↔ old i x := by
    constructor
    · intro h
      have e : q x = x := qinject (qfix (q x) ⟨i,h⟩)
      exact e ▸ h
    · intro h
      exact (qfix x ⟨i,h⟩).symm ▸ h
  let f (x : V) := q (p x)
  have old_case (x : V) (hx : selected x) (present : ∃ i, old i x) :
      f x = rep (signature old x) := by
    obtain ⟨i,hi⟩ := present
    exact (qfix _ ⟨i,(preserve i x).mpr hi⟩).trans (marked x hx ⟨i,hi⟩)
  have fresh_case (x : V) (hx : x ∈ fresh) : f x = q x :=
    congrArg q (inert x ((src_exact x).mp hx).2)
  refine ⟨f,fun x => p (r x),?_,?_,?_,?_,?_⟩
  · intro x; exact (congrArg p (rq (p x))).trans (pp x)
  · intro x; exact (congrArg q (pp (r x))).trans (qr x)
  · intro i x; exact (qpreserve i (p x)).trans (preserve i x)
  · intro y
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases has : ∃ i, old i x
      · exact Or.inl ⟨x,hx,has,(old_case x hx has).symm⟩
      · have member := (src_exact x).mpr ⟨hx,fun i h => has ⟨i,h⟩⟩
        exact Or.inr (onto ▸ (fresh_case x member).symm ▸ List.mem_map_of_mem member)
    · rintro (⟨x,hx,has,rfl⟩ | h)
      · exact ⟨x,hx,old_case x hx has⟩
      · rw [←onto] at h
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        exact ⟨x,((src_exact x).mp hx).1,fresh_case x hx⟩
  · intro x empty s t
    exact (congrArg q (inert x empty)).trans (outside x s t)

end E19Incidence

/-! Comparing multisets of point incidence signatures suffices to certify a
canonical representative of an ordered family of lines. -/
namespace E19Canonical

private theorem lift_perm {V K : Type} (code : V → K) {a b : List K} (perm : a.Perm b) :
    ∀ s : List V, s.map code = a → ∃ t : List V, s.Perm t ∧ t.map code = b := by
  induction perm with
  | nil =>
    intro s eq
    exact ⟨s,List.Perm.refl _,eq⟩
  | cons k p ih =>
    intro s eq
    cases s with
    | nil => simp at eq
    | cons x rest =>
      obtain ⟨h,tail⟩ := List.cons.inj eq
      obtain ⟨t,pt,et⟩ := ih rest tail
      exact ⟨x :: t,pt.cons x,by simp [h,et]⟩
  | swap k l rest =>
    intro s eq
    cases s with
    | nil => simp at eq
    | cons x s =>
      cases s with
      | nil => simp at eq
      | cons y tail =>
        obtain ⟨h,restEq⟩ := List.cons.inj eq
        obtain ⟨j,tailEq⟩ := List.cons.inj restEq
        exact ⟨y::x::tail,List.Perm.swap _ _ _,by simp [h,j,tailEq]⟩
  | trans p q ip iq =>
    intro s hs
    obtain ⟨t,pt,et⟩ := ip s hs
    obtain ⟨u,pu,eu⟩ := iq t et
    exact ⟨u,pt.trans pu,eu⟩

/-- Equality of incidence signatures as multisets, after any chosen ordering
of the lines, yields an isomorphism of the two line families. It fixes every
point outside both listed supports, in particular a common unused hole. -/
theorem represent {I V : Type} (A B : I → V → Prop) (xs ys : List V)
    (dx : xs.Nodup) (dy : ys.Nodup)
    (listedA : ∀ i v, A i v → v ∈ xs) (listedB : ∀ i v, B i v → v ∈ ys)
    (key : (xs.map (E19Incidence.signature A)).Perm (ys.map (E19Incidence.signature B))) :
    ∃ f g : V → V, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ i x, A i x ↔ B i (f x)) ∧ (∀ x, x ∉ xs → x ∉ ys → f x = x) := by
  classical
  obtain ⟨zs,per,eq⟩ := lift_perm (E19Incidence.signature B) key.symm ys rfl
  have len : xs.length = zs.length := by
    simpa using congrArg List.length eq.symm
  obtain ⟨f,g,gf,fg,onto,fix⟩ := E19Incidence.align_fresh xs zs dx (per.nodup_iff.mp dy) len
  have info : (xs.map (E19Incidence.signature A)) = xs.map (E19Incidence.signature B ∘ f) := by
    rw [←List.map_map,onto,eq]
  refine ⟨f,g,gf,fg,?_,?_⟩
  · intro i x
    by_cases inside : x ∈ xs
    · exact Iff.of_eq (congrFun (List.map_inj_left.mp info x inside) i)
    · have outside : f x ∉ ys := by
        intro mem
        have hz := per.mem_iff.mp mem
        rw [←onto] at hz
        obtain ⟨y,hy,e⟩ := List.mem_map.mp hz
        have yx : y = x := (gf y).symm.trans ((congrArg g e).trans (gf x))
        exact inside (yx ▸ hy)
      exact ⟨fun h => (inside (listedA i x h)).elim,fun h => (outside (listedB i _ h)).elim⟩
  · intro x hx hy
    exact fix x hx (fun h => hy (per.mem_iff.mpr h))

end E19Canonical

/-! The actual integer incidence keys used when sorting columns of a line-mask table. -/
namespace E19MaskKey

def key (v : Nat) : List Nat → Nat
  | [] => 0
  | m :: rest => (if m.testBit v then 1 else 0) + 2 * key v rest

def entry (ms : List Nat) (i v : Nat) : Bool :=
  (ms[i]?.map (fun m => m.testBit v)).getD false

theorem bit_key (ms : List Nat) (i v : Nat) : (key v ms).testBit i = entry ms i v := by
  induction ms generalizing i with
  | nil => simp [key,entry]
  | cons m rest ih =>
    cases i with
    | zero =>
      simp only [entry,List.getElem?_cons_zero,Option.map_some,Option.getD_some,key,Nat.testBit_zero]
      cases h : m.testBit v <;> simp [Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      have divide : key v (m :: rest) / 2 = key v rest := by
        simp only [key]
        cases h : m.testBit v <;> simp <;> omega
      rw [divide,ih]
      simp only [entry,List.getElem?_cons_succ]

/-- A permutation of the actual numeric census keys gives a point bijection
matching each line of the ordered tables and fixing every point outside the
two listed supports. An external canonicalizer need only exhibit the line
ordering and the multiset of keys. -/
theorem equal_key_multiset (left right xs ys : List Nat)
    (dx : xs.Nodup) (dy : ys.Nodup)
    (coverL : ∀ i v, entry left i v = true → v ∈ xs)
    (coverR : ∀ i v, entry right i v = true → v ∈ ys)
    (keys : (xs.map (fun v => key v left)).Perm (ys.map (fun v => key v right))) :
    ∃ f g : Nat → Nat, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ i x, entry left i x = true ↔ entry right i (f x) = true) ∧
      (∀ x, x ∉ xs → x ∉ ys → f x = x) := by
  let decode (m : Nat) (i : Nat) := m.testBit i = true
  have mapped := keys.map decode
  have signature_eq (ms : List Nat) :
      (decode ∘ (fun v => key v ms)) = E19Incidence.signature (fun i v => entry ms i v = true) := by
    funext v i
    simp only [Function.comp_apply,decode,E19Incidence.signature,bit_key]
  rw [List.map_map,List.map_map,signature_eq,signature_eq] at mapped
  exact E19Canonical.represent _ _ xs ys dx dy coverL coverR mapped

end E19MaskKey

namespace E19Transpose
open E19MaskKey

def transpose (height : Nat) (columns : List Nat) : List Nat :=
  (List.range height).map fun row => key row columns

theorem key_bound (bit : Nat) (xs : List Nat) : key bit xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [key]
  | cons x xs ih =>
    simp only [key,List.length_cons,Nat.pow_succ]
    cases x.testBit bit <;> simp <;> omega

private theorem roundtrip (cols : List Nat) (h v : Nat) (hv : v < cols.length)
    (bounded : ∀ c ∈ cols, c < 2 ^ h) : key v (transpose h cols) = cols[v] := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit_key]
  by_cases hi : i < h
  · have hrow : i < (transpose h cols).length := by simpa [transpose] using hi
    rw [entry,List.getElem?_eq_getElem hrow]
    simp only [Option.map_some,Option.getD_some,transpose,List.getElem_map,List.getElem_range,bit_key]
    simp [entry,List.getElem?_eq_getElem hv]
  · have none : (transpose h cols)[i]? = none :=
      List.getElem?_eq_none (by simpa [transpose] using Nat.le_of_not_gt hi)
    have lt : cols[v] < 2 ^ i := Nat.lt_of_lt_of_le (bounded _ (List.getElem_mem hv))
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt hi))
    simp [entry,none,Nat.testBit_lt_two_pow lt]

private theorem covered (xs : List Nat) (w : Nat) (small : ∀ m ∈ xs, m < 2 ^ w)
    (i v : Nat) (h : entry xs i v = true) : v ∈ List.range w := by
  apply List.mem_range.mpr
  apply Nat.lt_of_not_ge
  intro hi
  cases eq : xs[i]? with
  | none => simp [entry,eq] at h
  | some m =>
    have lt := Nat.lt_of_lt_of_le (small m (List.mem_of_getElem? eq))
      (Nat.pow_le_pow_right Nat.zero_lt_two hi)
    simp [entry,eq,Nat.testBit_lt_two_pow lt] at h

/-- The census sorts the packed incidence columns after ordering the lines.
Reading them back as row masks gives an isomorphic family for every ordering
of the columns. Unoccupied positions outside the working width stay fixed. -/
theorem reconstruct (ms : List Nat) (w : Nat) (small : ∀ m ∈ ms, m < 2 ^ w)
    (columns : List Nat) (order : ((List.range w).map (fun v => key v ms)).Perm columns) :
    ∃ f g : Nat → Nat, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ i x, entry ms i x = true ↔ entry (transpose ms.length columns) i (f x) = true) ∧
      (∀ x, w ≤ x → f x = x) := by
  have len : columns.length = w := by simpa using order.length_eq.symm
  have bound (c) (hc : c ∈ columns) : c < 2 ^ ms.length := by
    obtain ⟨v,_,eq⟩ := List.mem_map.mp (order.mem_iff.mpr hc)
    exact eq ▸ key_bound v ms
  have rep : (List.range w).map (fun v => key v (transpose ms.length columns)) = columns := by
    apply List.ext_getElem
    · simp [len]
    · intro i hi hj
      simpa using roundtrip columns ms.length i hj bound
  have rowBound (m) (hm : m ∈ transpose ms.length columns) : m < 2 ^ w := by
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hm
    simpa [←eq,←len] using key_bound i columns
  obtain ⟨f,g,gf,fg,inc,fix⟩ := equal_key_multiset ms (transpose ms.length columns)
    (List.range w) (List.range w) List.nodup_range List.nodup_range
    (covered ms w small) (covered _ w rowBound) (by rw [rep]; exact order)
  exact ⟨f,g,gf,fg,inc,fun x hx => fix x (by simpa using hx) (by simpa using hx)⟩

end E19Transpose

namespace E19Unordered
open E19MaskKey E19Transpose

def sameIncidence (f : Nat → Nat) (m n : Nat) := ∀ x, m.testBit x = n.testBit (f x)

def Equivalent (w : Nat) (left right : List Nat) : Prop :=
  ∃ f g : Nat → Nat, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
    (∀ x, w ≤ x → f x = x) ∧
    (∀ m ∈ left, ∃ n ∈ right, sameIncidence f m n) ∧
    (∀ n ∈ right, ∃ m ∈ left, sameIncidence f m n)

theorem trans {w : Nat} {a b c : List Nat} (ab : Equivalent w a b) (bc : Equivalent w b c) :
    Equivalent w a c := by
  obtain ⟨f,g,gf,fg,fixf,forward,backward⟩ := ab
  obtain ⟨u,v,vu,uv,fixu,next,prev⟩ := bc
  have merge {i j k} (ij : sameIncidence f i j) (jk : sameIncidence u j k) : sameIncidence (u ∘ f) i k :=
    fun x => (ij x).trans (jk (f x))
  refine ⟨u ∘ f,g ∘ v,?_,?_,?_,?_,?_⟩
  · intro x; simp [Function.comp_apply,vu,gf]
  · intro x; simp [Function.comp_apply,fg,uv]
  · intro x hx; simp [Function.comp_apply,fixf x hx,fixu x hx]
  · intro i hi
    obtain ⟨j,hj,ij⟩ := forward i hi
    obtain ⟨k,hk,jk⟩ := next j hj
    exact ⟨k,hk,merge ij jk⟩
  · intro k hk
    obtain ⟨j,hj,jk⟩ := prev k hk
    obtain ⟨i,hi,ij⟩ := backward j hj
    exact ⟨i,hi,merge ij jk⟩

/-- No property of the row-order search is needed. Every visited row permutation
and every permutation of its packed columns reconstructs an equivalent family
of unordered blocks, in both directions, with the same distinguished hole. -/
theorem normalize (w : Nat) (original rows columns : List Nat) (row_order : original.Perm rows)
    (small : ∀ m ∈ original, m < 2 ^ w)
    (column_order : ((List.range w).map (fun v => key v rows)).Perm columns) :
    Equivalent w original (transpose rows.length columns) := by
  have bounded (m) (hm : m ∈ rows) := small m (row_order.mem_iff.mpr hm)
  obtain ⟨f,g,gf,fg,inc,fix⟩ := reconstruct rows w bounded columns column_order
  let model := transpose rows.length columns
  have same : model.length = rows.length := by simp [model,transpose]
  have modelBound (i) (h : i < rows.length) : i < model.length := by simpa only [same] using h
  have row (i) (hi : i < rows.length) : sameIncidence f rows[i] (model[i]'(modelBound i hi)) := by
    intro x
    have e := (inc i x)
    have hm : i < model.length := modelBound i hi
    change entry rows i x = true ↔ entry model i (f x) = true at e
    simpa only [entry,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hm,
      Option.map_some,Option.getD_some] using Bool.eq_iff_iff.mpr e
  refine ⟨f,g,gf,fg,fix,?_,?_⟩
  · intro m hm
    obtain ⟨i,h,e⟩ := List.getElem_of_mem (row_order.mem_iff.mp hm)
    exact ⟨model[i]'(modelBound i h),List.getElem_mem _,e ▸ row i h⟩
  · intro n hn
    obtain ⟨i,h,e⟩ := List.getElem_of_mem (l := model) hn
    have hi : i < rows.length := by simpa only [same] using h
    exact ⟨rows[i],row_order.mem_iff.mpr (List.getElem_mem _),e ▸ row i hi⟩

end E19Unordered

namespace E19GeometricExtension
open E19MaskKey E19Select E19Unordered

def old (rows : List Nat) (i x : Nat) := entry rows i x = true

private theorem outside {rows : List Nat} {w : Nat} (bounded : ∀ m ∈ rows, m < 2^w)
    {x : Nat} (above : w ≤ x) (i : Nat) : ¬old rows i x := by
  cases eq : rows[i]? with
  | none => simp [old,entry,eq]
  | some m =>
    have small := Nat.lt_of_lt_of_le (bounded m (List.mem_of_getElem? eq))
      (Nat.pow_le_pow_right Nat.zero_lt_two above)
    simp [old,entry,eq,Nat.testBit_lt_two_pow small]

/-- A geometric extension with the listed old-incidence representatives occurs
in the numeric enumeration up to a bijection that fixes the distinguished hole.
The same bijection preserves each old block individually. -/
theorem capture (rows : List Nat) (newMask width size minimum cost : Nat)
    (available chosen : List Site) (fresh : List Nat)
    (rep : (Nat → Prop) → Nat)
    (repType : ∀ x, E19Incidence.signature (old rows)
      (rep (E19Incidence.signature (old rows) x)) = E19Incidence.signature (old rows) x)
    (linear : ∀ i x y, newMask.testBit x = true → newMask.testBit y = true →
      old rows i x → old rows i y → x = y)
    (chosenOK : chosen ∈ select 0 available)
    (representatives : ∀ y, y ∈ chosen.map Prod.snd ↔
      ∃ x, newMask.testBit x = true ∧ (∃ i, old rows i x) ∧
        rep (E19Incidence.signature (old rows) x) = y)
    (freshND : fresh.Nodup)
    (freshSpec : ∀ x, x ∈ fresh ↔ newMask.testBit x = true ∧ ∀ i, ¬old rows i x)
    (sizeCount : size = chosen.length + fresh.length)
    (smallLines : ∀ m ∈ rows, m < 2^width) (newBound : newMask < 2^12)
    (minimumSize : minimum ≤ size) (sizeLimit : size < 6)
    (fits : width + fresh.length ≤ 12)
    (budget : cost + (size * (size - 1) / 2 - 1) ≤ 23) :
    ∃ m ∈ extensions available width minimum cost,
      Equivalent 12 (newMask :: rows) (m :: rows) := by
  let target := List.range' width fresh.length
  have targetSpec (y : Nat) : y ∈ target ↔ width ≤ y ∧ y < width + fresh.length :=
    List.mem_range'_1
  have equalLength : fresh.length = target.length := by simp [target]
  obtain ⟨f,g,gf,fg,preserve,transport,fix⟩ := E19Incidence.normalize_extension
    (old rows) (fun x => newMask.testBit x = true) rep repType linear fresh target
    freshND (List.nodup_range' 1) equalLength freshSpec
    (fun x hx i => outside smallLines ((targetSpec x).mp hx).1 i)
  have freshCount : size - chosen.length = fresh.length := by omega
  obtain ⟨sub,dis⟩ := (select_spec available chosen 0).mp chosenOK
  have candidate := (extensions_spec available width minimum cost (withFresh width size chosen)).mpr
    ⟨chosen,sub,dis,size,sizeLimit,minimumSize,by omega,by omega,budget,rfl⟩
  have outsideFix (x : Nat) (high : 12 ≤ x) : f x = x := by
    have absent := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le newBound
      (Nat.pow_le_pow_right Nat.zero_lt_two high))
    apply fix x (fun i => outside smallLines (by omega) i)
    · exact fun hx => Bool.noConfusion (absent.symm.trans ((freshSpec x).mp hx).1)
    · intro hx
      have hy := ((targetSpec x).mp hx).2
      omega
  have newMatch : sameIncidence f newMask (withFresh width size chosen) := by
    intro x
    apply Bool.eq_iff_iff.mpr
    have geometric : newMask.testBit x = true ↔ ∃ z, newMask.testBit z = true ∧ f z = f x := by
      constructor
      · intro hx; exact ⟨x,hx,rfl⟩
      · rintro ⟨z,hz,eq⟩
        have zx : z = x := (gf z).symm.trans ((congrArg g eq).trans (gf x))
        exact zx ▸ hz
    rw [E19FreshMask.withFresh_spec,freshCount]
    exact geometric.trans ((transport (f x)).trans
      (or_congr (representatives (f x)).symm (targetSpec (f x))))
  have oldMatch (m : Nat) (hm : m ∈ rows) : sameIncidence f m m := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hm
    intro x
    have invariant := (preserve i x).symm
    simpa only [old,entry,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
      using Bool.eq_iff_iff.mpr invariant
  refine ⟨_,candidate,f,g,gf,fg,outsideFix,?_,?_⟩
  · intro m hm
    rcases List.mem_cons.mp hm with h | h
    · subst m; exact ⟨_,List.mem_cons_self,newMatch⟩
    · exact ⟨m,List.mem_cons_of_mem _ h,oldMatch m h⟩
  · intro n hn
    rcases List.mem_cons.mp hn with h | h
    · subst n; exact ⟨_,List.mem_cons_self,newMatch⟩
    · exact ⟨n,List.mem_cons_of_mem _ h,oldMatch n h⟩

end E19GeometricExtension

namespace E19RepresentativeTable
open E19MaskKey E19Select E19GeometricExtension

/-- Choose the first point with the requested nonempty incidence pattern.
The point immediately beyond the old support represents an empty pattern. -/
def site (rows : List Nat) (width k : Nat) : Nat :=
  if k = 0 then width else
    ((List.range width).find? (fun x => key x rows == k)).getD width

def owners (rows : List Nat) (width : Nat) : List Nat :=
  (List.range width).filter fun x => decide (key x rows ≠ 0 ∧ x = site rows width (key x rows))

def table (rows : List Nat) (width : Nat) : List Site :=
  (owners rows width).map fun x => (key x rows, x)

theorem nonempty (rows : List Nat) (x : Nat) :
    key x rows ≠ 0 ↔ ∃ i, old rows i x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro absent
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bit_key]
    simp only [Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr (fun hi => absent ⟨i,hi⟩)
  · rintro ⟨i,hi⟩ h
    have bit : (key x rows).testBit i = true := (bit_key rows i x).trans hi
    simp [h] at bit

private theorem outside (rows : List Nat) (width x : Nat)
    (bounded : ∀ m ∈ rows, m < 2^width) (high : width ≤ x) : key x rows = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit_key]
  cases eq : rows[i]? with
  | none => simp [entry,eq]
  | some m =>
    have small := Nat.lt_of_lt_of_le (bounded m (List.mem_of_getElem? eq))
      (Nat.pow_le_pow_right Nat.zero_lt_two high)
    simp [entry,eq,Nat.testBit_lt_two_pow small]

private theorem found (rows : List Nat) (width x : Nat) (bounded : ∀ m ∈ rows, m < 2^width)
    (nz : key x rows ≠ 0) :
    ∃ y, y < width ∧ key y rows = key x rows ∧ site rows width (key x rows) = y := by
  have low : x < width := Nat.lt_of_not_ge (fun high => nz (outside rows width x bounded high))
  cases result : (List.range width).find? (fun y => key y rows == key x rows) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp result x (List.mem_range.mpr low)) (by simp))
  | some y =>
    exact ⟨y,List.mem_range.mp (List.mem_of_find?_eq_some result),
      beq_iff_eq.mp (List.find?_some (p := fun z => key z rows == key x rows) result),by simp [site,nz,result]⟩

theorem site_key (rows : List Nat) (width : Nat) (bounded : ∀ m ∈ rows, m < 2^width)
    (x : Nat) : key (site rows width (key x rows)) rows = key x rows := by
  by_cases hz : key x rows = 0
  · simpa [site,hz] using outside rows width width bounded (Nat.le_refl _)
  · obtain ⟨y,_,hy,eq⟩ := found rows width x bounded hz
    exact (congrArg (fun t => key t rows) eq).trans hy

theorem listed (rows : List Nat) (width : Nat) (bounded : ∀ m ∈ rows, m < 2^width)
    (x : Nat) (used : ∃ i, old rows i x) :
    (key x rows,site rows width (key x rows)) ∈ table rows width := by
  have nz := (nonempty rows x).mpr used
  obtain ⟨y,low,hy,eq⟩ := found rows width x bounded nz
  apply List.mem_map.mpr
  refine ⟨y,List.mem_filter.mpr ⟨List.mem_range.mpr low,?_⟩,?_⟩
  · exact decide_eq_true ⟨fun z => nz (hy.symm.trans z),by rw [hy,eq]⟩
  · simp [hy,eq]

theorem table_entry (rows : List Nat) (width : Nat) (a : Site) (h : a ∈ table rows width) :
    a.1 = key a.2 rows ∧ a.2 = site rows width a.1 ∧ ∃ i, a.1.testBit i = true := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have cond := of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨i,hi⟩ := (nonempty rows x).mp cond.1
  exact ⟨rfl,cond.2,i,(bit_key rows i x).trans hi⟩

theorem separate (rows : List Nat) (width : Nat) :
    (table rows width).Pairwise (fun a b => a.1 ≠ b.1) := by
  apply List.pairwise_map.mpr
  have nd : (owners rows width).Nodup := List.nodup_range.sublist List.filter_sublist
  apply nd.imp_of_mem
  intro x y hx hy distinct same
  have hx' := (of_decide_eq_true (List.mem_filter.mp hx).2).2
  have hy' := (of_decide_eq_true (List.mem_filter.mp hy).2).2
  exact distinct (hx'.trans ((congrArg (site rows width) same).trans hy'.symm))

end E19RepresentativeTable

namespace E19MaskDisjoint
open E19Select E19MaskKey

/-- The accumulator-free reading of the exact numeric pruning predicate. -/
theorem pairwise_spec (used : Nat) (xs : List Site) :
    disjointFrom used xs ↔ (∀ a ∈ xs, a.1 &&& used = 0) ∧
      xs.Pairwise (fun a b => b.1 &&& a.1 = 0) := by
  induction xs generalizing used with
  | nil => simp [disjointFrom]
  | cons a xs ih =>
    rw [disjointFrom,ih,List.pairwise_cons]
    constructor
    · rintro ⟨ha,hall,pairs⟩
      have both (b) (hb : b ∈ xs) : b.1 &&& a.1 = 0 ∧ b.1 &&& used = 0 := by
        exact Nat.or_eq_zero_iff.mp ((Nat.and_or_distrib_left _ _ _).symm.trans (hall b hb))
      refine ⟨?_,fun b hb => (both b hb).1,pairs⟩
      intro b hb
      rcases List.mem_cons.mp hb with eq | rest
      · exact eq ▸ ha
      · exact (both b rest).2
    · rintro ⟨hall,separate,pairs⟩
      refine ⟨hall a List.mem_cons_self,?_,pairs⟩
      intro b hb
      rw [Nat.and_or_distrib_left,separate b hb,hall b (List.mem_cons_of_mem _ hb),Nat.zero_or]

/-- Two selected points have disjoint packed signatures exactly when no old row
contains both. This relates the recursion to the geometric linearity condition. -/
theorem key_disjoint (rows : List Nat) (x y : Nat) :
    key x rows &&& key y rows = 0 ↔ ∀ i, entry rows i x = true → entry rows i y = false := by
  constructor
  · intro h i hx
    have atBit := congrArg (fun n : Nat => n.testBit i) h
    simpa only [Nat.testBit_and,bit_key,hx,Bool.true_and,Nat.zero_testBit] using atBit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,bit_key,Nat.zero_testBit]
    cases bx : entry rows i x with
    | false => rfl
    | true => simp [h i bx]

/-- Exact characterization of selections of the actual incidence keys. -/
theorem chosen_spec (rows : List Nat) (candidates chosen : List Site)
    (keys : ∀ a ∈ chosen, a.1 = key a.2 rows) :
    chosen ∈ select 0 candidates ↔ chosen.Sublist candidates ∧
      chosen.Pairwise (fun a b => ∀ i, entry rows i b.2 = true → entry rows i a.2 = false) := by
  rw [select_spec,pairwise_spec]
  simp only [Nat.and_zero,implies_true,true_and]
  constructor
  · rintro ⟨sub,pairs⟩
    refine ⟨sub,pairs.imp_of_mem ?_⟩
    intro a b ha hb h
    exact (key_disjoint rows b.2 a.2).mp (by simpa only [← keys b hb,← keys a ha] using h)
  · rintro ⟨sub,pairs⟩
    refine ⟨sub,pairs.imp_of_mem ?_⟩
    intro a b ha hb h
    simpa only [keys b hb,keys a ha] using (key_disjoint rows b.2 a.2).mpr h

end E19MaskDisjoint

namespace E19MarkedSelection
open E19Select E19MaskKey E19MaskDisjoint

/-- Select the unique available representative of each old-point incidence
signature met by the new line. -/
noncomputable def marked (rows : List Nat) (mask : Nat) (available : List Site) : List Site := by
  classical
  exact available.filter (fun a => decide (∃ x, mask.testBit x = true ∧ key x rows = a.1))

theorem marked_mem (rows : List Nat) (mask : Nat) (available : List Site) (a : Site) :
    a ∈ marked rows mask available ↔
      a ∈ available ∧ ∃ x, mask.testBit x = true ∧ key x rows = a.1 := by
  classical
  simp only [marked,List.mem_filter,decide_eq_true_eq]

private theorem entry_eq (rows : List Nat) {x y : Nat} (same : key x rows = key y rows)
    (i : Nat) : entry rows i x = entry rows i y := by
  simpa only [bit_key] using congrArg (fun k : Nat => k.testBit i) same

/-- Geometric linearity forces the complete representative subsequence to
survive every bitwise-disjointness test in the numeric extension generator. -/
theorem visited (rows : List Nat) (mask : Nat) (available : List Site)
    (valid : ∀ a ∈ available, a.1 = key a.2 rows)
    (separate : available.Pairwise (fun a b => a.1 ≠ b.1))
    (linear : ∀ i x y, mask.testBit x = true → mask.testBit y = true →
      entry rows i x = true → entry rows i y = true → x = y) :
    marked rows mask available ∈ select 0 available := by
  classical
  let chosen := marked rows mask available
  have sub : chosen.Sublist available := List.filter_sublist
  have good (a) (ha : a ∈ chosen) := valid a (sub.subset ha)
  apply (chosen_spec rows available chosen good).mpr
  refine ⟨sub,(separate.sublist sub).imp_of_mem ?_⟩
  intro a b ha hb distinct i holdsB
  apply Bool.eq_false_iff.mpr
  intro holdsA
  obtain ⟨_,x,hx,kx⟩ := (marked_mem rows mask available a).mp ha
  obtain ⟨_,y,hy,ky⟩ := (marked_mem rows mask available b).mp hb
  have ex := entry_eq rows (kx.trans (good a ha)) i
  have ey := entry_eq rows (ky.trans (good b hb)) i
  have same := linear i x y hx hy (ex.trans holdsA) (ey.trans holdsB)
  exact distinct (kx.symm.trans ((congrArg (fun z => key z rows) same).trans ky))

/-- If each used signature has a listed representative, the selected points
have exactly the normalized occupied signatures of the new line. -/
theorem representative_sites (rows : List Nat) (mask : Nat) (available : List Site)
    (rep : Nat → Nat)
    (listed : ∀ x, (∃ i, entry rows i x = true) → (key x rows,rep (key x rows)) ∈ available)
    (assigned : ∀ a ∈ available, a.2 = rep a.1)
    (occupied : ∀ a ∈ available, ∃ i, a.1.testBit i = true) (y : Nat) :
    y ∈ (marked rows mask available).map Prod.snd ↔
      ∃ x, mask.testBit x = true ∧ (∃ i, entry rows i x = true) ∧ rep (key x rows) = y := by
  constructor
  · intro hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    obtain ⟨inList,x,hx,hk⟩ := (marked_mem rows mask available a).mp ha
    obtain ⟨i,hi⟩ := occupied a inList
    have incident : entry rows i x = true := by rw [← bit_key,hk]; exact hi
    exact ⟨x,hx,⟨i,incident⟩, (congrArg rep hk).trans (assigned a inList).symm⟩
  · rintro ⟨x,hx,used,rfl⟩
    exact List.mem_map.mpr ⟨(key x rows,rep (key x rows)),
      (marked_mem rows mask available _).mpr ⟨listed x used,x,hx,rfl⟩,rfl⟩

end E19MarkedSelection

namespace E19NumericalCapture
open E19MaskKey E19Select E19Unordered E19GeometricExtension

abbrev sig (rows : List Nat) (x : Nat) := E19Incidence.signature (old rows) x

private theorem equal_types (rows : List Nat) (x y : Nat) :
    key x rows = key y rows ↔ sig rows x = sig rows y := by
  constructor
  · intro h
    funext i
    apply propext
    have bit : entry rows i x = entry rows i y := by
      simpa only [bit_key] using congrArg (fun n : Nat => n.testBit i) h
    exact Bool.eq_iff_iff.mp bit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bit_key,bit_key]
    exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun h i))

private noncomputable def readKey (rows : List Nat) (t : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ x, sig rows x = t then key (Classical.choose h) rows else 0

private theorem readKey_of_point (rows : List Nat) (x : Nat) :
    readKey rows (sig rows x) = key x rows := by
  classical
  have h : ∃ z, sig rows z = sig rows x := ⟨x,rfl⟩
  simp only [readKey,dif_pos h]
  exact (equal_types rows _ _).mpr (Classical.choose_spec h)

/-- The actual numerical signature representatives determine which old sites are
selected. In particular, no assumption of a successful pruning test or a known
point bijection is needed to find an equivalent candidate. -/
theorem capture_from_keys (rows : List Nat) (mask width size minimum cost : Nat)
    (available : List Site) (fresh : List Nat) (site : Nat → Nat)
    (rowKey : ∀ a ∈ available, a.1 = key a.2 rows)
    (noDuplicates : available.Pairwise (fun a b => a.1 ≠ b.1))
    (listed : ∀ x, (∃ i, old rows i x) → (key x rows,site (key x rows)) ∈ available)
    (assigned : ∀ a ∈ available, a.2 = site a.1)
    (occupied : ∀ a ∈ available, ∃ i, a.1.testBit i = true)
    (representativeKey : ∀ x, key (site (key x rows)) rows = key x rows)
    (linear : ∀ i x y, mask.testBit x = true → mask.testBit y = true →
      old rows i x → old rows i y → x = y)
    (freshND : fresh.Nodup)
    (freshSpec : ∀ x, x ∈ fresh ↔ mask.testBit x = true ∧ ∀ i, ¬old rows i x)
    (sizeCount : size = (E19MarkedSelection.marked rows mask available).length + fresh.length)
    (smallLines : ∀ m ∈ rows, m < 2^width) (newBound : mask < 2^12)
    (minimumSize : minimum ≤ size) (sizeLimit : size < 6)
    (fits : width + fresh.length ≤ 12)
    (budget : cost + (size * (size - 1) / 2 - 1) ≤ 23) :
    ∃ m ∈ extensions available width minimum cost, Equivalent 12 (mask :: rows) (m :: rows) := by
  let rep (t : Nat → Prop) := site (readKey rows t)
  have repType (x : Nat) : sig rows (rep (sig rows x)) = sig rows x := by
    apply (equal_types rows _ _).mp
    simpa only [rep,readKey_of_point] using representativeKey x
  have reps (y : Nat) :
      y ∈ (E19MarkedSelection.marked rows mask available).map Prod.snd ↔
      ∃ x, mask.testBit x = true ∧ (∃ i, old rows i x) ∧ rep (sig rows x) = y := by
    simpa only [rep,readKey_of_point,old] using
      E19MarkedSelection.representative_sites rows mask available site listed assigned occupied y
  exact capture rows mask width size minimum cost available _ fresh rep repType linear
    (E19MarkedSelection.visited rows mask available rowKey noDuplicates linear) reps
    freshND freshSpec sizeCount smallLines newBound minimumSize sizeLimit fits budget

end E19NumericalCapture

namespace E19AutomaticExtension
open E19MaskKey E19Select E19GeometricExtension E19RepresentativeTable

def points (mask : Nat) : List Nat := (List.range 12).filter (fun x => mask.testBit x)
def occupied (rows : List Nat) (x : Nat) : Bool := key x rows != 0
def oldPoints (rows : List Nat) (mask : Nat) := (points mask).filter (occupied rows)
def fresh (rows : List Nat) (mask : Nat) := (points mask).filter (fun x => !(occupied rows x))

theorem point_spec {mask x : Nat} (bound : mask < 2^12) :
    x ∈ points mask ↔ mask.testBit x = true := by
  rw [points,List.mem_filter]
  refine ⟨And.right,fun hx => ⟨List.mem_range.mpr ?_,hx⟩⟩
  apply Nat.lt_of_not_ge
  intro high
  have bit := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound
    (Nat.pow_le_pow_right Nat.zero_lt_two high))
  exact Bool.noConfusion (bit.symm.trans hx)

theorem fresh_spec (rows : List Nat) {mask : Nat} (bound : mask < 2^12) (x : Nat) :
    x ∈ fresh rows mask ↔ mask.testBit x = true ∧ ∀ i, ¬old rows i x := by
  simp only [fresh,List.mem_filter,point_spec bound,occupied]
  have iff := nonempty rows x
  simp only [Bool.not_eq_true']
  constructor
  · rintro ⟨hx,hzero⟩
    refine ⟨hx,fun i hi => ?_⟩
    have occupiedBit : (key x rows != 0) = true := bne_iff_ne.mpr (iff.mpr ⟨i,hi⟩)
    exact Bool.noConfusion (hzero.symm.trans occupiedBit)
  · rintro ⟨hx,h⟩
    refine ⟨hx,Bool.eq_false_iff.mpr ?_⟩
    intro hb
    obtain ⟨i,hi⟩ := iff.mp (bne_iff_ne.mp hb)
    exact h i hi

private theorem old_spec (rows : List Nat) {mask : Nat} (bound : mask < 2^12) (x : Nat) :
    x ∈ oldPoints rows mask ↔ mask.testBit x = true ∧ key x rows ≠ 0 := by
  simp [oldPoints,occupied,point_spec bound]

theorem size_eq (rows : List Nat) {mask width : Nat} (bound : mask < 2^12)
    (small : ∀ m ∈ rows, m < 2^width)
    (linear : ∀ i x y, mask.testBit x = true → mask.testBit y = true →
      old rows i x → old rows i y → x = y) :
    (points mask).length =
      (E19MarkedSelection.marked rows mask (table rows width)).length + (fresh rows mask).length := by
  let chosen := E19MarkedSelection.marked rows mask (table rows width)
  let oldList := oldPoints rows mask
  have pointND : (points mask).Nodup := List.nodup_range.sublist List.filter_sublist
  have oldND : oldList.Nodup := pointND.sublist List.filter_sublist
  have chosenND : (chosen.map Prod.fst).Nodup :=
    List.pairwise_map.mpr ((separate rows width).sublist List.filter_sublist)
  have classND : (oldList.map (fun x => key x rows)).Nodup := by
    apply List.pairwise_map.mpr
    apply oldND.imp_of_mem
    intro x y hx hy different same
    obtain ⟨sx,nz⟩ := (old_spec rows bound x).mp hx
    obtain ⟨sy,_⟩ := (old_spec rows bound y).mp hy
    obtain ⟨i,ox⟩ := (nonempty rows x).mp nz
    have hxbit : (key x rows).testBit i = true := (bit_key rows i x).trans ox
    have oy : old rows i y := (bit_key rows i y).symm.trans (same ▸ hxbit)
    exact different (linear i x y sx sy ox oy)
  have perm : (oldList.map (fun x => key x rows)).Perm (chosen.map Prod.fst) := by
    apply (List.perm_ext_iff_of_nodup classND chosenND).mpr
    intro k
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨sx,nz⟩ := (old_spec rows bound x).mp hx
      have ha := listed rows width small x ((nonempty rows x).mp nz)
      exact List.mem_map.mpr ⟨_,(E19MarkedSelection.marked_mem _ _ _ _).mpr ⟨ha,x,sx,rfl⟩,rfl⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      obtain ⟨listedA,x,sx,hk⟩ := (E19MarkedSelection.marked_mem _ _ _ _).mp ha
      obtain ⟨_,_,i,used⟩ := table_entry _ _ a listedA
      have bit : (key x rows).testBit i = true := hk ▸ used
      have usedX : old rows i x := (bit_key rows i x).symm.trans bit
      exact List.mem_map.mpr ⟨x,(old_spec rows bound x).mpr ⟨sx,(nonempty rows x).mpr ⟨i,usedX⟩⟩,hk⟩
  have equal : oldList.length = chosen.length := by simpa using perm.length_eq
  have partition := List.length_eq_countP_add_countP (occupied rows) (l := points mask)
  change (points mask).length = chosen.length + (fresh rows mask).length
  rw [← equal]
  simpa [oldList,oldPoints,fresh,List.countP_eq_length_filter] using partition

theorem complete (rows : List Nat) (mask width minimum cost : Nat)
    (small : ∀ m ∈ rows, m < 2^width) (bound : mask < 2^12)
    (packed : ∀ x < width, key x rows ≠ 0) (widthLimit : width ≤ 12)
    (linear : ∀ i x y, mask.testBit x = true → mask.testBit y = true →
      old rows i x → old rows i y → x = y)
    (minSize : minimum ≤ (points mask).length) (maxSize : (points mask).length < 6)
    (budget : cost + ((points mask).length * ((points mask).length - 1) / 2 - 1) ≤ 23) :
    ∃ m ∈ extensions (table rows width) width minimum cost,
      E19Unordered.Equivalent 12 (mask :: rows) (m :: rows) := by
  have pointND : (points mask).Nodup := List.nodup_range.sublist List.filter_sublist
  have freshND : (fresh rows mask).Nodup := pointND.sublist List.filter_sublist
  have fits : width + (fresh rows mask).length ≤ 12 := by
    have inc : fresh rows mask ⊆ List.range' width (12-width) := by
      intro x hx
      have px := (List.mem_filter.mp hx).1
      have limit := List.mem_range.mp (List.mem_filter.mp px).1
      have absent := ((fresh_spec rows bound x).mp hx).2
      have above : width ≤ x := Nat.le_of_not_gt (fun low => by
        obtain ⟨i,hi⟩ := (nonempty rows x).mp (packed x low)
        exact absent i hi)
      exact List.mem_range'_1.mpr ⟨above,by omega⟩
    have len := freshND.length_le_of_subset inc
    simp only [List.length_range'] at len
    omega
  exact E19NumericalCapture.capture_from_keys rows mask width (points mask).length minimum cost
    (table rows width) (fresh rows mask) (site rows width)
    (fun a h => (table_entry _ _ a h).1) (separate _ _) (listed _ _ small)
    (fun a h => (table_entry _ _ a h).2.1) (fun a h => (table_entry _ _ a h).2.2)
    (site_key _ _ small) linear freshND (fresh_spec _ bound) (size_eq _ bound small linear)
    small bound minSize maxSize fits budget

end E19AutomaticExtension

namespace E19TransportExtension
open E19MaskKey E19Select E19Unordered E19GeometricExtension E19AutomaticExtension

/-- Permute the twelve usable vertices. Above index eleven all digits vanish. -/
def move (g : Nat → Nat) (mask : Nat) :=
  key 0 ((List.range 12).map fun y => if mask.testBit (g y) then 1 else 0)

theorem move_bound (g : Nat → Nat) (mask : Nat) : move g mask < 2^12 := by
  simpa [move] using E19Transpose.key_bound 0
    ((List.range 12).map fun y => if mask.testBit (g y) then 1 else 0)

private theorem inverse_fix {f g : Nat → Nat} (gf : ∀ x, g (f x) = x)
    (fix : ∀ x, 12 ≤ x → f x = x) {x : Nat} (high : 12 ≤ x) : g x = x := by
  simpa only [fix x high] using gf x

theorem move_bit {f g : Nat → Nat} (gf : ∀ x, g (f x) = x)
    (fix : ∀ x, 12 ≤ x → f x = x) {mask : Nat} (bound : mask < 2^12) (y : Nat) :
    (move g mask).testBit y = mask.testBit (g y) := by
  by_cases low : y < 12
  · rw [move,bit_key]
    have hi : y < ((List.range 12).map fun z => if mask.testBit (g z) then 1 else 0).length := by simpa
    simp only [entry,List.getElem?_eq_getElem hi,List.getElem_map,List.getElem_range,
      Option.map_some,Option.getD_some]
    cases mask.testBit (g y) <;> decide
  · have high := Nat.le_of_not_gt low
    rw [inverse_fix gf fix high]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (move_bound g mask)
      (Nat.pow_le_pow_right Nat.zero_lt_two high))]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound
      (Nat.pow_le_pow_right Nat.zero_lt_two high))).symm

theorem move_size {f g : Nat → Nat} (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x)
    (fix : ∀ x, 12 ≤ x → f x = x) {mask : Nat} (bound : mask < 2^12) :
    (points (move g mask)).length = (points mask).length := by
  have nd (n : Nat) : (points n).Nodup := List.nodup_range.sublist List.filter_sublist
  have mapped : ((points mask).map f).Nodup := List.pairwise_map.mpr ((nd mask).imp
    (fun diff h => diff ((gf _).symm.trans ((congrArg g h).trans (gf _)))))
  have perm : ((points mask).map f).Perm (points (move g mask)) := by
    apply (List.perm_ext_iff_of_nodup mapped (nd _)).mpr
    intro y
    rw [List.mem_map,point_spec (move_bound _ _),move_bit gf fix bound]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [gf]
      exact (point_spec bound).mp hx
    · intro hy
      exact ⟨g y,(point_spec bound).mpr hy,fg y⟩
  simpa only [List.length_map] using perm.length_eq.symm

set_option maxHeartbeats 800000 in
/-- A representative of the previous layer suffices for the next layer.
Only the incidence and size of the original new line, the previous
representative's compact support, and the numerical row budget are inputs. -/
theorem step {original model : List Nat} {mask width minimum cost : Nat}
    (previous : Equivalent 12 original model) (bound : mask < 2^12)
    (small : ∀ m ∈ model, m < 2^width)
    (packed : ∀ x < width, key x model ≠ 0) (widthLimit : width ≤ 12)
    (linear : ∀ m ∈ original, ∀ x y, mask.testBit x = true → mask.testBit y = true →
      m.testBit x = true → m.testBit y = true → x = y)
    (minSize : minimum ≤ (points mask).length) (maxSize : (points mask).length < 6)
    (budget : cost + ((points mask).length * ((points mask).length - 1) / 2 - 1) ≤ 23) :
    ∃ n ∈ extensions (E19RepresentativeTable.table model width) width minimum cost,
      Equivalent 12 (mask :: original) (n :: model) := by
  obtain ⟨f,g,gf,fg,fix,toModel,fromModel⟩ := previous
  have same : sameIncidence f mask (move g mask) := by
    intro x
    rw [move_bit gf fix bound,gf]
  have addRows (left right : Nat) (pairing : sameIncidence f left right) :
      Equivalent 12 (left :: original) (right :: model) := by
    refine ⟨f,g,gf,fg,fix,?_,?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | tail
      · exact ⟨_,List.mem_cons_self,pairing⟩
      · obtain ⟨n,hn,pair⟩ := toModel m tail
        exact ⟨n,List.mem_cons_of_mem _ hn,pair⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | tail
      · exact ⟨_,List.mem_cons_self,pairing⟩
      · obtain ⟨m,hm,pair⟩ := fromModel n tail
        exact ⟨m,List.mem_cons_of_mem _ hm,pair⟩
  have extended := addRows mask (move g mask) same
  have movedLinear (i x y : Nat) (hx : (move g mask).testBit x = true)
      (hy : (move g mask).testBit y = true) (ox : old model i x) (oy : old model i y) : x = y := by
    cases row : model[i]? with
    | none => simp [old,entry,row] at ox
    | some n =>
      obtain ⟨m,hm,inc⟩ := fromModel n (List.mem_of_getElem? row)
      have nx : n.testBit x = true := by simpa [old,entry,row] using ox
      have ny : n.testBit y = true := by simpa [old,entry,row] using oy
      have mx : m.testBit (g x) = true := by simpa only [fg,nx] using inc (g x)
      have my : m.testBit (g y) = true := by simpa only [fg,ny] using inc (g y)
      have eq := linear m hm (g x) (g y) ((move_bit gf fix bound x).symm.trans hx)
        ((move_bit gf fix bound y).symm.trans hy) mx my
      exact (fg x).symm.trans ((congrArg f eq).trans (fg y))
  have count := move_size gf fg fix bound
  obtain ⟨n,hn,next⟩ := complete model (move g mask) width minimum cost small (move_bound _ _)
    packed widthLimit movedLinear (by rwa [count]) (by rwa [count]) (by rwa [count])
  exact ⟨n,hn,trans extended next⟩

end E19TransportExtension

namespace E19LayerWitness
open E19MaskKey E19Transpose E19Unordered E19Select E19AutomaticExtension

def support (rows : List Nat) := rows.foldl (· ||| ·) 0
def width (rows : List Nat) :=
  let occupied := support rows
  (List.range 12).foldl (fun previous i => if occupied.testBit i then i+1 else previous) 0
def minimum (rows : List Nat) := rows.foldl (fun n m => max n (points m).length) 3
def loss (rows : List Nat) := (rows.map fun m =>
  let n := (points m).length; n * (n-1) / 2 - 1).sum

def candidates (rows : List Nat) :=
  extensions (E19RepresentativeTable.table rows (width rows)) (width rows) (minimum rows) (loss rows)

/-- A generator may choose any permutation of the old and new rows. Sorting
the incidence columns for that permutation supplies the point renaming. -/
structure Edge where
  mask : Nat
  order : List Nat
  deriving Repr

private def insertKey (k : Nat) : List Nat → List Nat
  | [] => [k]
  | h :: t => if k ≤ h then k :: h :: t else h :: insertKey k t

private def sortedKeys : List Nat → List Nat
  | [] => []
  | h :: t => insertKey h (sortedKeys t)

private theorem insert_perm (k : Nat) (xs : List Nat) : (insertKey k xs).Perm (k :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons h t ih =>
    by_cases le : k ≤ h
    · simp only [insertKey,if_pos le]; exact List.Perm.refl _
    · simp only [insertKey,if_neg le]
      exact (ih.cons h).trans (List.Perm.swap _ _ _)

private theorem sorted_perm (xs : List Nat) : (sortedKeys xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons h t ih => exact (insert_perm h (sortedKeys t)).trans (ih.cons h)

def reconstruct (rows : List Nat) :=
  let w := width rows
  let columns := sortedKeys ((List.range w).map fun v => key v rows)
  transpose rows.length columns

def valid (parent : List Nat) (layer : List (List Nat)) (edge : Edge) : Bool :=
  let child := edge.mask :: parent
  let w := width edge.order
  (child.isPerm edge.order) && decide (w ≤ 12) &&
    child.all (fun m => decide (m < 2^w)) && layer.contains (reconstruct edge.order)

def checked (parent : List Nat) (layer : List (List Nat)) (edges : List Edge) : Bool :=
  (candidates parent).all (fun m => edges.any (fun edge => edge.mask == m)) &&
  edges.all (valid parent layer)

private theorem wider {x y : List Nat} {w : Nat} (small : w ≤ 12)
    (eq : Equivalent w x y) : Equivalent 12 x y := by
  obtain ⟨f,g,gf,fg,fix,forward,backward⟩ := eq
  exact ⟨f,g,gf,fg,fun x h => fix x (Nat.le_trans small h),forward,backward⟩

theorem edge_sound {parent : List Nat} {layer : List (List Nat)} {e : Edge}
    (check : valid parent layer e = true) :
    reconstruct e.order ∈ layer ∧ Equivalent 12 (e.mask :: parent) (reconstruct e.order) := by
  simp only [valid,Bool.and_eq_true,List.isPerm_iff,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at check
  obtain ⟨⟨⟨perm,small⟩,bounds⟩,mem⟩ := check
  refine ⟨mem,wider small ?_⟩
  exact normalize (width e.order) _ e.order _ perm bounds (sorted_perm _).symm

/-- One certificate covers every numerical extension of this parent,
including masks that different row orders or point choices identify. -/
theorem covers {parent : List Nat} {layer : List (List Nat)} {es : List Edge}
    (pass : checked parent layer es = true) {m : Nat} (candidate : m ∈ candidates parent) :
    ∃ rows ∈ layer, Equivalent 12 (m :: parent) rows := by
  simp only [checked,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at pass
  obtain ⟨e,member,eq⟩ := pass.1 m candidate
  obtain ⟨inside,iso⟩ := edge_sound (pass.2 e member)
  exact ⟨_,inside,eq ▸ iso⟩

end E19LayerWitness

namespace E19CensusInvariants
open E19Unordered E19TransportExtension E19AutomaticExtension E19LayerWitness

abbrev sizeOfMask (m : Nat) := (points m).length

/-- On duplicate-free rows, a point isomorphism gives an actual permutation
of the rows after the same relabeling. Consequently it preserves the full
multiset of line sizes, including their multiplicities. -/
theorem size_multiset {left right : List Nat} (isom : Equivalent 12 left right)
    (dL : left.Nodup) (dR : right.Nodup) (bounded : ∀ m ∈ left, m < 2^12) :
    (left.map sizeOfMask).Perm (right.map sizeOfMask) := by
  obtain ⟨f,g,gf,fg,fix,forward,backward⟩ := isom
  have identity {m n : Nat} (b : m < 2^12) (pair : sameIncidence f m n) : move g m = n := by
    apply Nat.eq_of_testBit_eq
    intro y
    rw [move_bit gf fix b]
    simpa only [fg] using pair (g y)
  have movedND : (left.map (move g)).Nodup := by
    apply List.pairwise_map.mpr
    apply dL.imp_of_mem
    intro m n hm hn diff same
    apply diff
    apply Nat.eq_of_testBit_eq
    intro x
    have eq := congrArg (fun mask : Nat => mask.testBit (f x)) same
    simpa only [move_bit gf fix (bounded m hm),move_bit gf fix (bounded n hn),gf] using eq
  have reorder : (left.map (move g)).Perm right := by
    apply (List.perm_ext_iff_of_nodup movedND dR).mpr
    intro n
    constructor
    · intro h
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
      obtain ⟨r,hr,same⟩ := forward m hm
      rwa [identity (bounded m hm) same]
    · intro hn
      obtain ⟨m,hm,same⟩ := backward n hn
      exact List.mem_map.mpr ⟨m,hm,identity (bounded m hm) same⟩
  have out := reorder.map sizeOfMask
  rw [List.map_map] at out
  have equal : left.map (sizeOfMask ∘ move g) = left.map sizeOfMask :=
    List.map_inj_left.mpr (fun m hm => move_size gf fg fix (bounded m hm))
  rw [equal] at out
  exact out

theorem numerical_budgets {xs ys : List Nat}
    (same : (xs.map sizeOfMask).Perm (ys.map sizeOfMask)) :
    minimum xs = minimum ys ∧ loss xs = loss ys := by
  constructor
  · have eq := same.foldl_eq' (f := max) (fun a _ b _ z => by omega) 3
    simpa [minimum,List.foldl_map] using eq
  · let charge (n : Nat) := n * (n-1) / 2 - 1
    have eq := (same.map charge).sum_nat
    simpa [loss,List.map_map,Function.comp_def,charge] using eq

end E19CensusInvariants

namespace E19CensusAdvance
open E19MaskKey E19Select E19Unordered E19AutomaticExtension E19CensusInvariants E19LayerWitness

/-- The executable invariants of a census representative include the actual
support width and exactly one copy of each row. -/
def regular (model : List Nat) : Bool :=
  decide model.Nodup && decide (width model ≤ 12) &&
  model.all (fun m => decide (m < 2^(width model))) &&
  (List.range (width model)).all (fun x => key x model != 0)

/-- A certified finite layer covers every extension of an isomorphic original
family. The minimum line size and loss budget are calculated on the original
family and are transported to its representative by the size-multiset theorem. -/
theorem advance {original model : List Nat} {mask : Nat} {layer : List (List Nat)}
    {edges : List Edge} (previous : Equivalent 12 original model)
    (originalND : original.Nodup) (bounded : ∀ m ∈ original, m < 2^12)
    (representative : regular model = true) (pass : checked model layer edges = true)
    (newBound : mask < 2^12)
    (linear : ∀ m ∈ original, ∀ x y, mask.testBit x = true → mask.testBit y = true →
      m.testBit x = true → m.testBit y = true → x = y)
    (minSize : minimum original ≤ (points mask).length) (maxSize : (points mask).length < 6)
    (budget : loss original + ((points mask).length * ((points mask).length - 1) / 2 - 1) ≤ 23) :
    ∃ rows ∈ layer, Equivalent 12 (mask :: original) rows := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    bne_iff_ne] at representative
  obtain ⟨⟨⟨modelND,widthLimit⟩,small⟩,packed⟩ := representative
  obtain ⟨sameMin,sameLoss⟩ := numerical_budgets (size_multiset previous originalND modelND bounded)
  obtain ⟨m,hm,iso⟩ := E19TransportExtension.step (width := width model)
    (minimum := minimum model) (cost := loss model) previous newBound small packed widthLimit linear
    (sameMin ▸ minSize) maxSize (sameLoss ▸ budget)
  obtain ⟨rows,member,normalize⟩ := covers pass hm
  exact ⟨rows,member,trans iso normalize⟩

end E19CensusAdvance

namespace E19CensusInduction
open E19Unordered E19AutomaticExtension E19LayerWitness E19CensusAdvance

/-- A family grows in nondecreasing order of line size. Its restrictions are
exactly pairwise linearity, the size window and the loss budget for twelve
usable vertices. The newest row is stored at the head. -/
inductive Legal : List Nat → Prop where
  | empty : Legal []
  | extend {rows : List Nat} {m : Nat} (previous : Legal rows) (bound : m < 2^12)
      (linear : ∀ r ∈ rows, ∀ x y, m.testBit x = true → m.testBit y = true →
        r.testBit x = true → r.testBit y = true → x = y)
      (lower : minimum rows ≤ (points m).length) (upper : (points m).length < 6)
      (budget : loss rows + ((points m).length * ((points m).length - 1) / 2 - 1) ≤ 23) :
      Legal (m :: rows)

theorem Legal.bounds {rows : List Nat} (legal : Legal rows) : ∀ m ∈ rows, m < 2^12 := by
  induction legal with
  | empty => simp
  | extend _ bound _ _ _ _ ih =>
    intro m member
    rcases List.mem_cons.mp member with eq | existing
    · rw [eq]; exact bound
    · exact ih m existing

private theorem empty_iso : Equivalent 12 [] [] := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,?_,?_⟩ <;> simp

/-- If every model in each certified layer has a checked table, the census
contains an isomorphic representative of every legal original family up to
the last covered depth. Hypotheses concern only finite tables and the input
geometry, with no assumptions about the canonicalizer. -/
theorem represented (catalog : Nat → List (List Nat)) (depth : Nat)
    (start : [] ∈ catalog 0)
    (tables : ∀ i < depth, ∀ p ∈ catalog i, ∃ edges,
      regular p = true ∧ checked p (catalog (i+1)) edges = true)
    {rows : List Nat} (legal : Legal rows) (distinct : rows.Nodup) (short : rows.length ≤ depth) :
    ∃ p ∈ catalog rows.length, Equivalent 12 rows p := by
  induction legal with
  | empty => exact ⟨[],start,empty_iso⟩
  | @extend rows m previous bound linear lower upper budget ih =>
    have shorter : rows.length < depth := by simp only [List.length_cons] at short; omega
    have previousND := (List.nodup_cons.mp distinct).2
    obtain ⟨p,member,iso⟩ := ih previousND (Nat.le_of_lt shorter)
    obtain ⟨edges,regularity,checks⟩ := tables rows.length shorter p member
    exact advance iso previousND previous.bounds regularity checks bound linear lower upper budget

end E19CensusInduction

namespace E19IndexedCensus
open E19LayerWitness

/-- A binary address picks a row from a nonempty catalogue. Low bits are
consumed first. At a leaf every remaining address selects that same row. -/
inductive Bank where
  | leaf (model : List Nat)
  | branch (left right : Bank)

def Bank.rows : Bank → List (List Nat)
  | .leaf model => [model]
  | .branch l r => l.rows ++ r.rows

def Bank.atAddress : Bank → Nat → List Nat
  | .leaf model, _ => model
  | .branch l r, addr =>
    if addr % 2 = 0 then l.atAddress (addr / 2) else r.atAddress (addr / 2)

theorem Bank.address_mem (bank : Bank) (address : Nat) : bank.atAddress address ∈ bank.rows := by
  induction bank generalizing address with
  | leaf model => exact List.mem_cons_self
  | branch l r ihL ihR =>
    simp only [Bank.atAddress,Bank.rows,List.mem_append]
    split
    · exact Or.inl (ihL _)
    · exact Or.inr (ihR _)

structure IndexedEdge where
  edge : Edge
  address : Nat

/-- Check the displayed target at its logarithmic-length address. The proof
uses only its membership in the catalogue, so the generator's choice
of addresses carries no mathematical assumption. -/
def indexedValid (parent : List Nat) (bank : Bank) (e : IndexedEdge) : Bool :=
  let child := e.edge.mask :: parent
  let w := width e.edge.order
  child.isPerm e.edge.order && decide (w ≤ 12) &&
    child.all (fun m => decide (m < 2^w)) &&
    (bank.atAddress e.address == reconstruct e.edge.order)

def indexedChecked (parent : List Nat) (bank : Bank) (edges : List IndexedEdge) : Bool :=
  (candidates parent).all (fun m => edges.any (fun e => e.edge.mask == m)) &&
    edges.all (indexedValid parent bank)

theorem valid_of_address {parent : List Nat} {bank : Bank} {e : IndexedEdge}
    (pass : indexedValid parent bank e = true) : valid parent bank.rows e.edge = true := by
  simp only [indexedValid,Bool.and_eq_true,beq_iff_eq] at pass
  simp only [valid,Bool.and_eq_true,List.contains_iff_mem]
  exact ⟨pass.1,pass.2 ▸ bank.address_mem e.address⟩

theorem checked_of_addresses {parent : List Nat} {bank : Bank} {edges : List IndexedEdge}
    (pass : indexedChecked parent bank edges = true) :
    checked parent bank.rows (edges.map IndexedEdge.edge) = true := by
  simp only [indexedChecked, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at pass
  simp only [checked, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  constructor
  · intro m hm
    obtain ⟨e,he,maskEq⟩ := pass.1 m hm
    exact ⟨e.edge,List.mem_map.mpr ⟨e,he,rfl⟩,maskEq⟩
  · intro e he
    obtain ⟨i,member,rfl⟩ := List.mem_map.mp he
    exact valid_of_address (pass.2 i member)

/-- A table for a whole subtree can be assembled from its two child tables. -/
def Transition (previous next : Bank) : Prop :=
  ∀ p ∈ previous.rows, ∃ edges, E19CensusAdvance.regular p = true ∧
    checked p next.rows edges = true

theorem leaf_entry (model : List Nat) (next : Bank) (edges : List IndexedEdge)
    (regularity : E19CensusAdvance.regular model = true)
    (accepted : indexedChecked model next edges = true) : Transition (.leaf model) next := by
  intro p member
  have h : p = model := List.mem_singleton.mp member
  subst p
  exact ⟨_,regularity,checked_of_addresses accepted⟩

theorem branch_entries {l r next : Bank} (left : Transition l next) (right : Transition r next) :
    Transition (.branch l r) next := by
  intro p member
  rcases List.mem_append.mp member with hl | hr
  · exact left p hl
  · exact right p hr

/-- An exact old catalogue and one indexed transition cover the next row of
any original legal family. The bound and linearity come from the input itself. -/
theorem extend_family {old next : Bank} {m : Nat} {rows : List Nat}
    (coverage : ∃ p ∈ old.rows, E19Unordered.Equivalent 12 rows p)
    (transition : Transition old next) (legal : E19CensusInduction.Legal (m :: rows))
    (nd : rows.Nodup) : ∃ p ∈ next.rows, E19Unordered.Equivalent 12 (m :: rows) p := by
  obtain ⟨p,hp,iso⟩ := coverage
  obtain ⟨edges,regularity,pass⟩ := transition p hp
  cases legal with
  | extend previous bound linear lower upper budget =>
    exact E19CensusAdvance.advance iso nd previous.bounds regularity pass bound linear lower upper budget

end E19IndexedCensus

/-! Store one hexadecimal digit per color in the order of the large lines followed
by the remaining unordered vertex pairs. The kernel checks the decoded rows. -/
namespace E19Packed

def keys (masks : List Nat) : List Nat :=
  masks ++ (List.range 13).flatMap fun i => ((List.range i).map fun j => 2^i + 2^j).filter fun edge =>
    !(masks.any fun m => (m &&& edge) == edge)

def unpack : List Nat → Nat → List (Nat × Nat)
  | [],_ => []
  | m :: ms,code => (m,code % 16) :: unpack ms (code / 16)

def tableOK (limit : Nat) (large : List Nat) (table : List (Nat × Nat)) : Bool :=
  let rows := table.map Prod.fst
  let present := large.all (fun m => rows.contains m)
  let pairs := (List.range 13).all fun i => (List.range i).all fun j =>
    let edge := 2^i + 2^j
    large.any (fun m => (m &&& edge) == edge) || rows.contains edge
  let valid := table.all fun a => decide (a.2 < limit) && table.all fun b =>
    a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0
  present && pairs && valid

def good (limit : Nat) (entry : List Nat × Nat) : Bool :=
  tableOK limit entry.1 (unpack (keys entry.1) entry.2)

def sixSeven : List (List Nat × Nat) := [
  ([31,225,290,548,1064,2096],0x91453a02867b0186374b25786a29302769a8a943169574b258543210),
  ([37,25,22,42,76,112,3968],0x543217ba98606873129a68573292184768467953572639a4180321045),
  ([69,41,38,74,140,240,3840],0x43219ba68750538716a98175694a195478367623549862928170032145),
  ([7,2072,648,592,1168,2272,3840],0xb8a59746032143857694a357624603897a6516a38a1527142891032450),
  ([2051,81,74,146,2076,2272,3840],0x43b9a750261849167582658394711832476538037a04962a0215043),
  ([131,2057,74,2066,156,2272,3840],0x43a9b6528170545261798289436173785a426923763041890103425),
  ([131,81,74,2066,156,2272,3840],0x3591b627a48065428a6437934612758925386479478031120102356),
  ([131,73,42,82,156,2272,3840],0x2386b794a5016745396421785495163722a35894727609180103246),
  ([69,41,2177,2120,142,240,3840],0x3b5a1480927675645621a8378a92671348675321915846980301245),
  ([2065,641,592,1168,30,2272,3840],0xa0b235946178159875316628319368750964346a542817924002153),
  ([7,2072,304,592,1168,2272,3840],0xb987654a03214836832575a79643465a81a92217ab6357168491043250),
  ([2051,38,74,146,2076,2272,3840],0x4523ba798610134628797b5439689817542603407136a2750215403),
  ([131,38,74,2066,156,2272,3840],0x3b98a564120765442538761638574122a49517668072a8390102435),
  ([2065,304,592,1168,30,2272,3840],0xb740a125983627686421a67a980736428519276453a591375003214),
  ([19,37,73,2177,142,240,3840],0x2ba19038465787654335972a8684659b725749682a1681130201354),
  ([2051,304,592,1168,2076,2272,3840],0x40a8b56713293487618769154091563a07269a5280a274482105433),
  ([19,304,592,1168,2076,2272,3840],0xb32065914a789474098a86a039428765312768a3751251461025430),
  ([11,304,592,1168,2076,2272,3840],0xb3a5796041825a7ab82932059742870616a86315597461401025433),
  ([35,304,592,1168,2076,2272,3840],0xb986a4013275876725386a74903087245109185a966246a31204351),
  ([2051,648,592,1168,2076,2272,3840],0x4867b2a139054916a7058a80346a193205796728546278412105343),
  ([11,1096,648,1168,2076,2272,3840],0xa9251860b734b62648658073b237649a98213a94981765511023450),
  ([11,648,592,1168,2076,2272,3840],0xa693b2501487b4598702704a248796508196a781432665911024353),
  ([7,1096,648,1168,2076,2272,3840],0x7624ba510839a8709a6975842389765041689216134203651025347),
  ([7,1096,648,592,1168,2272,3840],0xba9687540321527388249658323907854a159a613472869716a1032450),
  ([137,81,74,146,2076,2272,3840],0x34560b7a89125495126378316894277485329167045398060214035),
  ([81,74,2057,2066,156,2272,3840],0x47659b02a3815835419264239715826473819737862976400103245),
  ([73,49,42,82,156,2272,3840],0x2841b659a30776543543a127632a587616792345882861a90103245),
  ([69,41,2084,2120,142,240,3840],0x3985ba671420765465243a7849a5623721984763148a91290302156),
  ([131,644,2068,1092,1176,2272,3840],0x7631ba0982453a979a4627813947685205175913863024760213450),
  ([19,2068,1092,644,1176,2272,3840],0x4ba85260319763a389697420754692036838a117852015761023454),
  ([11,2068,1092,644,1176,2272,3840],0xa3659b4712089876a9724590497038621a862598153310761023454),
  ([7,2068,1092,644,1176,2272,3840],0xab15480926379b438959640a9348701678769028765411532103452),
  ([1027,1092,2068,592,1176,2272,3840],0x1ba5328609478a535470188170963476947656a922a253812013450),
  ([19,1092,644,592,1176,2272,3840],0x7b05a1498623359643a7249a6294783048376a67850109521025341),
  ([259,2068,1092,592,1176,2272,3840],0xb1a3650798244396ab8560414791a69752964328762758132103450),
  ([131,2068,1092,592,1176,2272,3840],0xb7a1853026949419a546812936a24857908a4501876763320213450),
  ([19,2068,1092,592,1176,2272,3840],0xba235147096883989535708a627a98544a157636a12143271024350),
  ([11,2068,1092,592,1176,2272,3840],0x7ba0328456193a8385654092856972439541761972a678311023450),
  ([7,2068,1092,592,1176,2272,3840],0x3b4a9701628597b8137516a83067814985a52624397647322103450),
  ([2051,2068,304,592,1176,2272,3840],0xa7b0265198433863a139168759647a7967a35a02462258192104350),
  ([131,2068,304,592,1176,2272,3840],0x725b831049a639a85374769218416729a7605a08762850410214353),
  ([35,2068,304,592,1176,2272,3840],0xba63749125083a78439650892460427aa4176156762159801203543),
  ([19,2068,304,592,1176,2272,3840],0x7ba053819426a9886043650382928a548a77165421a631791024350),
  ([11,2068,304,592,1176,2272,3840],0xb8345960a7124283945a6502898276053a458768a47611901024353),
  ([7,2068,304,592,1176,2272,3840],0x9a04683b125768a169245827611086728ab95367419933453204510),
  ([7,328,304,592,1176,2272,3840],0xba5987460321564393654b71369847162531622975a878a42014350),
  ([7,1064,584,560,1104,2144,3968],0x4ab5310762898932a6584379438a12826719476387609a55410541230),
  ([161,194,324,584,1104,2144,3968],0xb71a802935648524a418a35a68264239ba4679a063100789750354121),
  ([49,194,324,584,1104,2144,3968],0x13ba60892475a48932b15a179643154942938676a653a810720543210)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixSeven_checked : sixSeven.all (good 12) = true := by decide +kernel

end E19Packed

/-! Check the used vertices of each color once per line. -/
namespace E19Packed.Fast

abbrev Row := Nat × Nat
def mark (used : Nat → Nat) (a : Row) (c : Nat) :=
  if c = a.2 then used c ||| a.1 else used c

def scan (limit : Nat) : List Row → (Nat → Nat) → Bool
  | [],_ => true
  | a :: xs,used =>
    decide (a.2 < limit) && ((used a.2 &&& a.1) == 0) && scan limit xs (mark used a)

theorem scan_spec (limit : Nat) (xs : List Row) (used : Nat → Nat)
    (ok : scan limit xs used = true) :
    (∀ a ∈ xs, a.2 < limit ∧ (used a.2 &&& a.1) = 0) ∧
      (∀ a ∈ xs, ∀ b ∈ xs, a.2 = b.2 → a.1 ≠ b.1 → (a.1 &&& b.1) = 0) := by
  induction xs generalizing used with
  | nil => simp
  | cons a xs ih =>
    have allFacts : a.2 < limit ∧ (used a.2 &&& a.1) = 0 ∧ scan limit xs (mark used a) = true := by
      simpa only [scan,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using ok
    obtain ⟨bounds,conflicts⟩ := ih (mark used a) allFacts.2.2
    have splitMask (b : Row) (hb : b ∈ xs) (same : b.2 = a.2) :
        (used b.2 &&& b.1) = 0 ∧ (a.1 &&& b.1) = 0 := by
      have previously := (bounds b hb).2
      change (mark used a b.2 &&& b.1) = 0 at previously
      rw [mark,if_pos same,Nat.and_or_distrib_right] at previously
      exact Nat.or_eq_zero_iff.mp previously
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with eq | rest
      · subst b
        exact ⟨allFacts.1,allFacts.2.1⟩
      · refine ⟨(bounds b rest).1,?_⟩
        by_cases same : b.2 = a.2
        · exact (splitMask b rest same).1
        · simpa only [mark,if_neg same] using (bounds b rest).2
    · intro b hb c hc same diff
      rcases List.mem_cons.mp hb with eq | restB
      · subst b
        rcases List.mem_cons.mp hc with eq | restC
        · subst c
          exact (diff rfl).elim
        · exact (splitMask c restC same.symm).2
      · rcases List.mem_cons.mp hc with eq | restC
        · subst c
          rw [Nat.and_comm]
          exact (splitMask b restB same).2
        · exact conflicts b restB c restC same diff

def quick (limit : Nat) (r : List Nat × Nat) : Bool :=
  scan limit (unpack (keys r.1) r.2) (fun _ => 0)

private theorem unpack_keys (ks : List Nat) (code : Nat) : (unpack ks code).map Prod.fst = ks := by
  induction ks generalizing code with
  | nil => rfl
  | cons a rest ih => simp only [unpack,List.map_cons,ih]

theorem quick_sound (limit : Nat) (r : List Nat × Nat) (ok : quick limit r = true) :
    good limit r = true := by
  let rows := unpack (keys r.1) r.2
  obtain ⟨bound,pairwise⟩ := scan_spec limit rows (fun _ => 0) ok
  have rowKeys : rows.map Prod.fst = keys r.1 := unpack_keys _ _
  have present : r.1.all (fun m => (rows.map Prod.fst).contains m) = true := by
    apply List.all_eq_true.mpr
    intro m hm
    apply List.contains_iff_mem.mpr
    rw [rowKeys]
    exact List.mem_append_left _ hm
  have pairs : (List.range 13).all (fun i => (List.range i).all fun j =>
      let edge := 2^i + 2^j
      r.1.any (fun m => (m &&& edge) == edge) || (rows.map Prod.fst).contains edge) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    let edge := 2^i + 2^j
    by_cases inside : r.1.any (fun m => (m &&& edge) == edge) = true
    · exact Bool.or_eq_true_iff.mpr (Or.inl inside)
    · apply Bool.or_eq_true_iff.mpr
      right
      apply List.contains_iff_mem.mpr
      rw [rowKeys]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨i,hi,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,hj,rfl⟩,?_⟩⟩
      simpa only [Bool.not_eq_true'] using (Bool.eq_false_iff.mpr inside)
  have valid : rows.all (fun a => decide (a.2 < limit) && rows.all fun b =>
      a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0) = true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (bound a ha).1,List.all_eq_true.mpr ?_⟩
    intro b hb
    by_cases sameMask : a.1 = b.1
    · simp [sameMask]
    · by_cases sameColor : a.2 = b.2
      · simp [sameColor,pairwise a ha b hb sameColor sameMask]
      · simp [sameColor]
  change ((_ && _ && _) = true)
  simpa only [Bool.and_eq_true,and_assoc] using And.intro present (And.intro pairs valid)

theorem all_good (limit : Nat) (rs : List (List Nat × Nat))
    (h : rs.all (quick limit) = true) : rs.all (good limit) = true :=
  List.all_eq_true.mpr fun r hr => quick_sound limit r (List.all_eq_true.mp h r hr)

end E19Packed.Fast

namespace E19PaletteDecision
open E19Packed.Fast

/-- The five-color part of the census assigns one octal digit to each large line. -/
def decode : List Nat → Nat → List Row
  | [], _ => []
  | m :: ms, code => (m, code % 8) :: decode ms (code / 8)

def assigned : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | m :: ms, code, q => if q = m then code % 8 else assigned ms (code / 8) q

theorem assigned_mem (rows : List Nat) (code q : Nat) (h : q ∈ rows) :
    (q,assigned rows code q) ∈ decode rows code := by
  induction rows generalizing code with
  | nil => simp at h
  | cons m ms ih =>
    by_cases eq : q = m
    · subst q
      simp [assigned,decode]
    · rw [assigned,if_neg eq,decode]
      exact List.mem_cons_of_mem _ (ih _ (List.mem_cons.mp h |>.resolve_left eq))

def fiveOK (rows : List Nat) (code : Nat) : Bool :=
  scan 5 (decode rows code) (fun _ => 0)

/-- Every accepted record supplies a total coloring into five colors. Different
intersecting large lines get different colors, irrespective of their order. -/
theorem five_sound {rows : List Nat} {code : Nat} (ok : fiveOK rows code = true) :
    ∃ c : Nat → Fin 5, ∀ m ∈ rows, ∀ n ∈ rows, m ≠ n → m &&& n ≠ 0 → c m ≠ c n := by
  obtain ⟨bounds,conflicts⟩ := scan_spec 5 (decode rows code) (fun _ => 0) ok
  refine ⟨fun m => ⟨assigned rows code m % 5,Nat.mod_lt _ (by decide)⟩,?_⟩
  intro m hm n hn different overlap equal
  have a := assigned_mem rows code m hm
  have b := assigned_mem rows code n hn
  have same := congrArg Fin.val equal
  change assigned rows code m % 5 = assigned rows code n % 5 at same
  rw [Nat.mod_eq_of_lt (bounds _ a).1,Nat.mod_eq_of_lt (bounds _ b).1] at same
  exact overlap (conflicts _ a _ b same different)

/-- A missing point, a five-coloring of the large lines, or a named member of
the previously checked full-color table exhausts the output record types. -/
inductive Verdict where
  | smaller
  | five (code : Nat)
  | table (index : Nat)

def accepts (bank : List (List Nat)) (rows : List Nat) : Verdict → Bool
  | .smaller => (List.range 12).any fun i => rows.all fun m => !(m.testBit i)
  | .five code => fiveOK rows code
  | .table i => match bank[i]? with
    | none => false
    | some target => rows.isPerm target

theorem accepted_cases {bank : List (List Nat)} {rows : List Nat} {v : Verdict}
    (ok : accepts bank rows v = true) :
    (∃ i < 12, ∀ m ∈ rows, m.testBit i = false) ∨
    (∃ c : Nat → Fin 5, ∀ m ∈ rows, ∀ n ∈ rows, m ≠ n → m &&& n ≠ 0 → c m ≠ c n) ∨
    (∃ target ∈ bank, rows.Perm target) := by
  cases v with
  | smaller =>
    obtain ⟨i,hi,hm⟩ := List.any_eq_true.mp ok
    exact Or.inl ⟨i,List.mem_range.mp hi,fun m h => by simpa using List.all_eq_true.mp hm m h⟩
  | five code => exact Or.inr (Or.inl (five_sound ok))
  | table i =>
    simp only [accepts] at ok
    cases h : bank[i]? with
    | none => simp [h] at ok
    | some target =>
      rw [h] at ok
      exact Or.inr (Or.inr ⟨target,List.mem_of_getElem? h,List.isPerm_iff.mp ok⟩)

/-- The exceptional branch carries a checked coloring of every large line
and every uncovered pair, after a permutation of the large-line list. -/
def Covered (rows : List Nat) : Prop :=
  (∃ i < 12, ∀ m ∈ rows, m.testBit i = false) ∨
  (∃ c : Nat → Fin 5, ∀ m ∈ rows, ∀ n ∈ rows, m ≠ n → m &&& n ≠ 0 → c m ≠ c n) ∨
  (∃ target code, rows.Perm target ∧ E19Packed.good 13 (target,code) = true)

theorem certified {bank : List (List Nat × Nat)} {rows : List Nat} {v : Verdict}
    (verified : bank.all (E19Packed.good 13) = true)
    (ok : accepts (bank.map Prod.fst) rows v = true) : Covered rows := by
  rcases accepted_cases ok with small | five | ⟨target,mem,perm⟩
  · exact Or.inl small
  · exact Or.inr (Or.inl five)
  · obtain ⟨⟨r,code⟩,found,eq⟩ := List.mem_map.mp mem
    change r = target at eq
    subst target
    exact Or.inr (Or.inr ⟨r,code,perm,List.all_eq_true.mp verified _ found⟩)

theorem cover_page {bank : List (List Nat × Nat)} {page : List (List Nat × Verdict)}
    (verified : bank.all (E19Packed.good 13) = true)
    (checked : page.all (fun e => accepts (bank.map Prod.fst) e.1 e.2) = true) :
    ∀ p ∈ page, Covered p.1 :=
  fun _ hp => certified verified (List.all_eq_true.mp checked _ hp)

end E19PaletteDecision

namespace E19SurvivorRouter
open E19IndexedCensus E19CensusInduction E19Unordered E19LayerWitness

def charge (size : Nat) : Nat := size * (size - 1) / 2 - 1

def cap (rows : List Nat) : Nat :=
  min (11 - rows.length) ((23 - loss rows) / charge (minimum rows))

def allowsCut (rows : List Nat) (k code : Nat) : Bool :=
  decide (0 < k ∧ k + cap rows ≤ 5 ∧ rows.Nodup) &&
    E19Packed.Fast.scan k (E19PaletteDecision.decode rows code) (fun _ => 0)

/-- Every original six-line representative has an arithmetic palette
certificate or a checked address in the smaller continuation catalogue. -/
def Routed (allRows active : Bank) : Prop :=
  ∀ p ∈ allRows.rows, (∃ k code, allowsCut p k code = true) ∨ p ∈ active.rows

theorem cutLeaf (model : List Nat) (active : Bank) (k code : Nat)
    (ok : allowsCut model k code = true) : Routed (.leaf model) active := by
  intro p hp
  have eq : p = model := List.mem_singleton.mp hp
  subst p
  exact Or.inl ⟨k,code,ok⟩

theorem keepLeaf (model : List Nat) (active : Bank) (index : Nat)
    (eq : active.atAddress index = model) : Routed (.leaf model) active := by
  intro p hp
  have name : p = model := List.mem_singleton.mp hp
  subst p
  exact Or.inr (eq ▸ active.address_mem index)

theorem routeBranch {l r active : Bank} (a : Routed l active) (b : Routed r active) :
    Routed (.branch l r) active := by
  intro p hp
  rcases List.mem_append.mp hp with left | right
  · exact a p left
  · exact b p right

def CutWitness (original : List Nat) (allRows : Bank) : Prop :=
  ∃ p ∈ allRows.rows, Equivalent 12 original p ∧ ∃ k code, allowsCut p k code = true

/-- Apply the entire certified next transition or return the precise old model
with its whole-subtree palette certificate. Neither representation is assumed to
respect the order in which the original rows were supplied. -/
theorem applyLayer {allRows active next : Bank} (route : Routed allRows active)
    (step : Transition active next) {m : Nat} {old : List Nat}
    (original : ∃ p ∈ allRows.rows, Equivalent 12 old p)
    (legal : Legal (m :: old)) (distinct : old.Nodup) :
    CutWitness old allRows ∨ ∃ q ∈ next.rows, Equivalent 12 (m :: old) q := by
  obtain ⟨p,hp,iso⟩ := original
  rcases route p hp with cert | member
  · exact Or.inl ⟨p,hp,iso,cert⟩
  · exact Or.inr (extend_family ⟨p,member,iso⟩ step legal distinct)

end E19SurvivorRouter

namespace E19SurvivorPruning

/-- Colors are numbered from zero. Adjacency may be specialized to intersecting masks. -/
def Proper (adj : Nat → Nat → Prop) (rows : List Nat) (paint : Nat → Nat) (k : Nat) : Prop :=
  (∀ x ∈ rows, paint x < k) ∧
  (∀ x ∈ rows, ∀ y ∈ rows, x ≠ y → adj x y → paint x ≠ paint y)

def Colorable (adj : Nat → Nat → Prop) (rows : List Nat) (k : Nat) : Prop :=
  ∃ paint, Proper adj rows paint k

theorem weaken {adj rows k K} (h : Colorable adj rows k) (le : k ≤ K) : Colorable adj rows K := by
  obtain ⟨paint, bound, proper⟩ := h
  exact ⟨paint,fun x hx => Nat.lt_of_lt_of_le (bound x hx) le,proper⟩

/-- Any list of new lines with distinct allowed colors can be added to an
old coloring without changing the colors of old lines outside that list. -/
theorem extend_assignment {adj old future k} {base assign : Nat → Nat}
    (h : Proper adj old base k) (bounded : ∀ x ∈ future, assign x < k)
    (distinct : ∀ x ∈ future, ∀ y ∈ future, x ≠ y → assign x ≠ assign y)
    (available : ∀ x ∈ future, ∀ y ∈ old, (adj x y ∨ adj y x) → assign x ≠ base y) :
    Colorable adj (future ++ old) k := by
  let paint := fun x => if x ∈ future then assign x else base x
  refine ⟨paint, ?_, ?_⟩
  · intro x hx
    by_cases xf : x ∈ future
    · simpa [paint,xf] using bounded x xf
    · simpa [paint,xf] using h.1 x ((List.mem_append.mp hx).resolve_left xf)
  · intro x hx y hy ne edge
    by_cases xf : x ∈ future
    · by_cases yf : y ∈ future
      · simpa [paint,xf,yf] using distinct x xf y yf ne
      · have yo := (List.mem_append.mp hy).resolve_left yf
        simpa [paint,xf,yf] using available x xf y yo (Or.inl edge)
    · have xo := (List.mem_append.mp hx).resolve_left xf
      by_cases yf : y ∈ future
      · simpa [paint,xf,yf] using (available y yf x xo (Or.inr edge)).symm
      · have yo := (List.mem_append.mp hy).resolve_left yf
        simpa [paint,xf,yf] using h.2 x xo y yo ne edge

theorem one_new_color {adj rows k} (h : Colorable adj rows k) (m : Nat) :
    Colorable adj (m :: rows) (k + 1) := by
  obtain ⟨base, oldBound, oldProper⟩ := h
  have raised : Proper adj rows base (k + 1) :=
    ⟨fun x hx => Nat.lt_trans (oldBound x hx) (Nat.lt_succ_self _),oldProper⟩
  have extended := extend_assignment (future := [m]) (assign := fun _ => k) raised
    (fun _ _ => Nat.lt_succ_self k)
    (by intro x hx y hy ne; have ex := List.mem_singleton.mp hx
        have ey := List.mem_singleton.mp hy; exact False.elim (ne (ex.trans ey.symm)))
    (fun _ _ y hy _ => Nat.ne_of_gt (oldBound y hy))
  simpa only [List.cons_append,List.nil_append] using extended

theorem subtree {adj old k} (base : Colorable adj old k) (future : List Nat) :
    Colorable adj (future ++ old) (k + future.length) := by
  induction future with
  | nil => simpa using base
  | cons m rest ih =>
    simpa [Nat.add_assoc] using one_new_color ih m

theorem safe_capacity {adj old k cap} (base : Colorable adj old k) (future : List Nat)
    (maximum : future.length ≤ cap) (room : k + cap ≤ 5) : Colorable adj (future ++ old) 5 :=
  weaken (subtree base future) (by omega)

theorem cost_floor (charge : Nat → Nat) (future : List Nat) (floor : Nat)
    (lower : ∀ m ∈ future, floor ≤ charge m) :
    future.length * floor ≤ (future.map charge).sum := by
  induction future with
  | nil => simp
  | cons m rest ih =>
    have first := lower m List.mem_cons_self
    have tail := ih (fun x hx => lower x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    omega

theorem room_of_loss (charge : Nat → Nat) (future : List Nat) (floor spent : Nat)
    (positive : 0 < floor) (lower : ∀ m ∈ future, floor ≤ charge m)
    (budget : spent + (future.map charge).sum ≤ 23) :
    future.length ≤ (23 - spent) / floor := by
  apply (Nat.le_div_iff_mul_le positive).mpr
  have h := cost_floor charge future floor lower
  omega

theorem subtree_of_loss {adj old k} (base : Colorable adj old k) (future : List Nat)
    (charge : Nat → Nat) (floor spent : Nat) (positive : 0 < floor)
    (lower : ∀ m ∈ future, floor ≤ charge m) (budget : spent + (future.map charge).sum ≤ 23)
    (slack : k + (23 - spent) / floor ≤ 5) : Colorable adj (future ++ old) 5 :=
  safe_capacity base future (room_of_loss charge future floor spent positive lower budget) slack

end E19SurvivorPruning

namespace E19CensusBound
open E19AutomaticExtension E19LayerWitness E19CensusInduction

private theorem start_le (initial : Nat) (xs : List Nat) :
    initial ≤ xs.foldl (fun n m => max n (points m).length) initial := by
  induction xs generalizing initial with
  | nil => exact Nat.le_refl _
  | cons m xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem minimum_three (rows : List Nat) : 3 ≤ minimum rows := start_le 3 rows

/-- Count the rows of each of the two higher possible sizes. -/
def ofSize (s : Nat) (rows : List Nat) : Nat :=
  rows.countP (fun m => (points m).length == s)

theorem profile {rows : List Nat} (legal : Legal rows) :
    loss rows = 2 * rows.length + 3 * ofSize 4 rows + 7 * ofSize 5 rows ∧ loss rows ≤ 23 := by
  induction legal with
  | empty => decide
  | @extend rows m prev bound linear lower upper budget ih =>
    let n := (points m).length
    have low : 3 ≤ n := Nat.le_trans (minimum_three _) lower
    have size : n = 3 ∨ n = 4 ∨ n = 5 := by change n < 6 at upper; omega
    have cost : loss (m :: rows) = n * (n-1) / 2 - 1 + loss rows := by
      simp only [loss,List.map_cons,List.sum_cons,n]
    have count (s : Nat) : ofSize s (m :: rows) = ofSize s rows + (if n == s then 1 else 0) := by
      simp only [ofSize,List.countP_cons,n]
    constructor
    · rw [cost,count 4,count 5,List.length_cons,ih.1]
      rcases size with h | h | h <;> rw [h] <;> simp <;> omega
    · rw [cost]; change loss rows + (n * (n-1) / 2 - 1) ≤ 23 at budget; omega

theorem length_le_eleven {rows : List Nat} (legal : Legal rows) : rows.length ≤ 11 := by
  have h := profile legal
  omega

/-- Eleven certified transitions suffice for every legal original family. -/
theorem complete (catalog : Nat → List (List Nat)) (start : [] ∈ catalog 0)
    (tables : ∀ i < 11, ∀ p ∈ catalog i, ∃ edges,
      E19CensusAdvance.regular p = true ∧ checked p (catalog (i+1)) edges = true)
    {rows : List Nat} (legal : Legal rows) (nd : rows.Nodup) :
    ∃ p ∈ catalog rows.length, E19Unordered.Equivalent 12 rows p :=
  represented catalog 11 start tables legal nd (length_le_eleven legal)

end E19CensusBound

namespace E19PaletteJoin
open E19PaletteDecision

def CoveredList (models : List (List Nat)) : Prop := ∀ m ∈ models, Covered m

theorem page_models (page : List (List Nat × Verdict)) (verified : ∀ p ∈ page, Covered p.1) :
    CoveredList (page.map Prod.fst) := by
  intro m hm
  obtain ⟨p,member,rfl⟩ := List.mem_map.mp hm
  exact verified p member

theorem append {left right : List (List Nat)} (a : CoveredList left) (b : CoveredList right) :
    CoveredList (left ++ right) := by
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact a _ h
  · exact b _ h

end E19PaletteJoin

namespace E19PaletteTransport
open E19Unordered

def Missing (w : Nat) (rows : List Nat) : Prop :=
  ∃ i < w, ∀ m ∈ rows, m.testBit i = false

def Colorable (k : Nat) (rows : List Nat) : Prop :=
  ∃ c : Nat → Fin k, ∀ m ∈ rows, ∀ n ∈ rows, m ≠ n → m &&& n ≠ 0 → c m ≠ c n

/-- A smaller-support witness pulls back to a smaller-support witness on the original sites. -/
theorem missing_of_equivalent {w : Nat} {left right : List Nat}
    (h : Equivalent w left right) (small : Missing w right) : Missing w left := by
  obtain ⟨f,g,_,fg,fix,forward,_⟩ := h
  obtain ⟨i,hi,miss⟩ := small
  have low : g i < w := by
    apply Nat.lt_of_not_ge
    intro high
    have eq : g i = i := (fix (g i) high).symm.trans (fg i)
    omega
  refine ⟨g i,low,?_⟩
  intro m hm
  obtain ⟨n,hn,agree⟩ := forward m hm
  calc
    m.testBit (g i) = n.testBit (f (g i)) := agree (g i)
    _ = n.testBit i := by rw [fg]
    _ = false := miss n hn

/-- The intersection graph coloring transfers for every palette size and every site width. -/
theorem coloring_of_equivalent {w k : Nat} {left right : List Nat}
    (h : Equivalent w left right) (colored : Colorable k right) : Colorable k left := by
  classical
  obtain ⟨f,_,_,_,_,forward,_⟩ := h
  obtain ⟨c,proper⟩ := colored
  let repr (m : Nat) := if hm : m ∈ left then Classical.choose (forward m hm) else 0
  have spec (m : Nat) (hm : m ∈ left) :
      repr m ∈ right ∧ sameIncidence f m (repr m) := by
    dsimp only [repr]
    rw [dif_pos hm]
    exact Classical.choose_spec (forward m hm)
  refine ⟨fun m => c (repr m),?_⟩
  intro m hm n hn different intersect
  have a := spec m hm
  have b := spec n hn
  have distinct : repr m ≠ repr n := by
    intro eq
    apply different
    apply Nat.eq_of_testBit_eq
    intro x
    exact (a.2 x).trans ((congrArg (fun q : Nat => q.testBit (f x)) eq).trans (b.2 x).symm)
  have overlap : repr m &&& repr n ≠ 0 := by
    intro disjoint
    apply intersect
    apply Nat.eq_of_testBit_eq
    intro x
    have atSite := congrArg (fun q : Nat => q.testBit (f x)) disjoint
    change (repr m &&& repr n).testBit (f x) = (0 : Nat).testBit (f x) at atSite
    simp only [Nat.testBit_and,Nat.zero_testBit] at atSite ⊢
    rw [a.2 x,b.2 x]
    exact atSite
  exact proper (repr m) a.1 (repr n) b.1 distinct overlap

/-- Equality of the underlying unordered row lists uses the identity site permutation. -/
theorem equivalent_of_perm {w : Nat} {a b : List Nat} (p : a.Perm b) : Equivalent w a b := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro m hm
    exact ⟨m,p.mem_iff.mp hm,fun _ => rfl⟩
  · intro m hm
    exact ⟨m,p.mem_iff.mpr hm,fun _ => rfl⟩

/-- The third branch carries the original checked packed table and the literal
site isomorphism consumed by the Fin 13 coloring theorem. -/
def Classified (rows : List Nat) : Prop :=
  Missing 12 rows ∨ Colorable 5 rows ∨
    ∃ target code, Equivalent 12 rows target ∧ E19Packed.good 13 (target, code) = true

theorem classify {left right : List Nat} (h : Equivalent 12 left right)
    (verified : E19PaletteDecision.Covered right) : Classified left := by
  rcases verified with small | five | ⟨target,code,perm,check⟩
  · exact Or.inl (missing_of_equivalent h small)
  · exact Or.inr (Or.inl (coloring_of_equivalent h five))
  · exact Or.inr (Or.inr ⟨target,code,E19Unordered.trans h (equivalent_of_perm perm),check⟩)

theorem classify_from_catalog {rows : List Nat} {catalog : List (List Nat)}
    (verified : E19PaletteJoin.CoveredList catalog)
    (represented : ∃ model ∈ catalog, Equivalent 12 rows model) : Classified rows := by
  obtain ⟨model,hm,equiv⟩ := represented
  exact classify equiv (verified model hm)

end E19PaletteTransport

namespace E19SurvivorSafety
open E19AutomaticExtension E19LayerWitness E19CensusInduction E19Unordered
open E19IndexedCensus E19SurvivorRouter
abbrev overlap (m n : Nat) : Prop := m &&& n ≠ 0

def SafePrefix (old : List Nat) : Prop :=
  ∀ future : List Nat, Legal (future ++ old) → E19PaletteTransport.Colorable 5 (future ++ old)

def Alternative (bank : Bank) (rows : List Nat) : Prop :=
  SafePrefix rows ∨ ∃ p ∈ bank.rows, Equivalent 12 rows p

private theorem fold_mono (rows : List Nat) (a b : Nat) (ab : a ≤ b) :
    rows.foldl (fun n m => max n (points m).length) a ≤
    rows.foldl (fun n m => max n (points m).length) b := by
  induction rows generalizing a b with
  | nil => exact ab
  | cons m rest ih =>
    apply ih
    exact Nat.max_le.mpr ⟨Nat.le_trans ab (Nat.le_max_left _ _),Nat.le_max_right _ _⟩

private theorem fold_starts (rows : List Nat) (n : Nat) :
    n ≤ rows.foldl (fun a m => max a (points m).length) n := by
  induction rows generalizing n with
  | nil => exact Nat.le_refl _
  | cons m rest ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem minimum_extension (future old : List Nat) : minimum old ≤ minimum (future ++ old) := by
  simp only [minimum, List.foldl_append]
  exact fold_mono old _ _ (fold_starts future 3)

private theorem allowed_sizes {future old : List Nat} (legal : Legal (future ++ old)) :
    ∀ m ∈ future, minimum old ≤ (points m).length ∧ (points m).length < 6 := by
  induction future with
  | nil => simp
  | cons m tail ih =>
    cases legal with
    | extend previous _ _ lower upper _ =>
      intro x hx
      rcases List.mem_cons.mp hx with eq | rest
      · subst x
        exact ⟨Nat.le_trans (minimum_extension tail old) lower,upper⟩
      · exact ih previous x rest

private theorem charge_mono_small {a b : Nat} (three : 3 ≤ a) (le : a ≤ b) (short : b < 6) :
    charge a ≤ charge b := by
  have aa : a = 3 ∨ a = 4 ∨ a = 5 := by omega
  have bb : b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases aa with h|h|h <;> rcases bb with j|j|j <;> subst a <;> subst b <;>
    first | decide | omega

private theorem charge_positive {old : List Nat} (fit : minimum old < 6) :
    0 < charge (minimum old) := by
  have three := E19CensusBound.minimum_three old
  have h : minimum old = 3 ∨ minimum old = 4 ∨ minimum old = 5 := by omega
  rcases h with j|j|j <;> rw [j] <;> decide

private theorem loss_append (future old : List Nat) :
    loss (future ++ old) = (future.map (fun m => charge (points m).length)).sum + loss old := by
  induction future with
  | nil => simp [loss]
  | cons m rest ih =>
    change charge (points m).length + loss (rest ++ old) =
      (charge (points m).length + (rest.map (fun q => charge (points q).length)).sum) + loss old
    rw [ih, Nat.add_assoc]

/-- The loss and length of the actual original family bound every extension,
including future rows whose old representative was obtained by a site isomorphism. -/
theorem extension_length {future old : List Nat} (legal : Legal (future ++ old)) :
    future.length ≤ cap old := by
  cases future with
  | nil => exact Nat.zero_le _
  | cons m rest =>
    let future := m :: rest
    have all := allowed_sizes legal
    have first := all m List.mem_cons_self
    have fit : minimum old < 6 := Nat.lt_of_le_of_lt first.1 first.2
    have minimumSize := E19CensusBound.minimum_three old
    have costBound := (E19CensusBound.profile legal).2
    rw [loss_append] at costBound
    have maxLoss := E19SurvivorPruning.room_of_loss (fun q => charge (points q).length)
      future (charge (minimum old)) (loss old) (charge_positive fit)
      (fun q h => charge_mono_small minimumSize (all q h).1 (all q h).2) (by omega)
    have maxLength := E19CensusBound.length_le_eleven legal
    simp only [List.length_append] at maxLength
    have len : future.length ≤ 11 - old.length := by
      change (m :: rest).length ≤ 11 - old.length
      omega
    change future.length ≤ cap old
    unfold cap
    rw [Nat.min_def]
    split <;> assumption

private theorem packed_colors {p : List Nat} {k code : Nat} (pos : 0 < k)
    (ok : E19Packed.Fast.scan k (E19PaletteDecision.decode p code) (fun _ => 0) = true) :
    E19PaletteTransport.Colorable k p := by
  obtain ⟨bounds,conflicts⟩ := E19Packed.Fast.scan_spec k _ _ ok
  refine ⟨fun m => ⟨E19PaletteDecision.assigned p code m % k,Nat.mod_lt _ pos⟩,?_⟩
  intro x hx y hy ne cross equal
  have a := E19PaletteDecision.assigned_mem p code x hx
  have b := E19PaletteDecision.assigned_mem p code y hy
  have eq := congrArg Fin.val equal
  change E19PaletteDecision.assigned p code x % k = E19PaletteDecision.assigned p code y % k at eq
  rw [Nat.mod_eq_of_lt (bounds _ a).1,Nat.mod_eq_of_lt (bounds _ b).1] at eq
  exact cross (conflicts _ a _ b eq ne)

private theorem from_fin {k rows} (h : E19PaletteTransport.Colorable k rows) :
    E19SurvivorPruning.Colorable overlap rows k := by
  obtain ⟨c,proper⟩ := h
  exact ⟨fun x => (c x).val,fun x _ => (c x).isLt,
    fun x hx y hy ne edge eq => proper x hx y hy ne edge (Fin.ext eq)⟩

private theorem to_five {rows} (h : E19SurvivorPruning.Colorable overlap rows 5) :
    E19PaletteTransport.Colorable 5 rows := by
  obtain ⟨c,bound,proper⟩ := h
  refine ⟨fun x => ⟨c x % 5,Nat.mod_lt _ (by decide)⟩,?_⟩
  intro x hx y hy ne edge equal
  have eq := congrArg Fin.val equal
  change c x % 5 = c y % 5 at eq
  rw [Nat.mod_eq_of_lt (bound x hx),Nat.mod_eq_of_lt (bound y hy)] at eq
  exact proper x hx y hy ne edge eq

theorem cut_is_safe {p old : List Nat} {k code : Nat}
    (original : Legal old) (distinct : old.Nodup) (isom : Equivalent 12 old p)
    (ok : allowsCut p k code = true) : SafePrefix old := by
  simp only [allowsCut,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨pos,room,modelND⟩,accepted⟩ := ok
  have sizes := E19CensusInvariants.size_multiset isom distinct modelND original.bounds
  obtain ⟨sameMin,sameLoss⟩ := E19CensusInvariants.numerical_budgets sizes
  have sameLength : old.length = p.length := by simpa using sizes.length_eq
  have sameCap : cap old = cap p := by simp only [cap,sameLength,sameMin,sameLoss]
  have colors := E19PaletteTransport.coloring_of_equivalent isom (packed_colors pos accepted)
  intro future extended
  exact to_five (E19SurvivorPruning.safe_capacity (from_fin colors) future (extension_length extended)
    (by simpa only [sameCap] using room))

theorem safe_cons {old : List Nat} (safe : SafePrefix old) (m : Nat) : SafePrefix (m :: old) := by
  intro future legal
  have h := safe (future ++ [m]) (by simpa [List.append_assoc] using legal)
  simpa [List.append_assoc] using h

/-- One actual census transition preserves the alternative for arbitrary inputs.
A single pruning witness discharges every future branch of the input family. -/
theorem advance {source active next : Bank} (route : Routed source active)
    (step : Transition active next) {m : Nat} {old : List Nat}
    (known : Alternative source old) (legal : Legal (m :: old)) (nd : (m :: old).Nodup) :
    Alternative next (m :: old) := by
  rcases known with safe | previous
  · exact Or.inl (safe_cons safe m)
  · have distinct := (List.nodup_cons.mp nd).2
    rcases applyLayer route step previous legal distinct with cut | retained
    · obtain ⟨p,_,isom,k,code,ok⟩ := cut
      have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      exact Or.inl (safe_cons (cut_is_safe before distinct isom ok) m)
    · exact Or.inr retained

theorem classify {bank : Bank} {rows : List Nat} (known : Alternative bank rows)
    (legal : Legal rows) (colors : E19PaletteJoin.CoveredList bank.rows) :
    E19PaletteTransport.Classified rows := by
  rcases known with safe | retained
  · exact Or.inr (Or.inl (safe [] legal))
  · exact E19PaletteTransport.classify_from_catalog colors retained

end E19SurvivorSafety

namespace E19CensusOrder
open E19AutomaticExtension E19LayerWitness E19Unordered E19CensusInduction
abbrev card (m : Nat) := (points m).length

/-- Conditions on a family of unordered rows. They make no assumption
about the ordering chosen for the census. -/
structure Geometry (rows : List Nat) : Prop where
  distinct : rows.Nodup
  bounded : ∀ m ∈ rows, m < 2^12
  size : ∀ m ∈ rows, 3 ≤ card m ∧ card m < 6
  linear : ∀ m ∈ rows, ∀ r ∈ rows, m ≠ r → ∀ x y, m.testBit x = true → m.testBit y = true →
    r.testBit x = true → r.testBit y = true → x = y
  budget : loss rows ≤ 23

private theorem perm_iso {xs ys : List Nat} (p : xs.Perm ys) : Equivalent 12 xs ys := by
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · exact fun m hm => ⟨m,p.mem_iff.mp hm,fun _ => rfl⟩
  · exact fun m hm => ⟨m,p.mem_iff.mpr hm,fun _ => rfl⟩

theorem Geometry.perm {xs ys : List Nat} (geo : Geometry xs) (p : xs.Perm ys) : Geometry ys := by
  have eq := E19CensusInvariants.numerical_budgets (p.map E19CensusInvariants.sizeOfMask)
  exact ⟨p.nodup geo.distinct,fun m h => geo.bounded m (p.mem_iff.mpr h),
    fun m h => geo.size m (p.mem_iff.mpr h),
    fun m hm r hr => geo.linear m (p.mem_iff.mpr hm) r (p.mem_iff.mpr hr),eq.2 ▸ geo.budget⟩

private theorem fold_max_le (n z : Nat) (rows : List Nat) (lo : z ≤ n) (all : ∀ m ∈ rows, card m ≤ n) :
    rows.foldl (fun a m => max a (card m)) z ≤ n := by
  induction rows generalizing z with
  | nil => exact lo
  | cons m rows ih =>
    exact ih _ (Nat.max_le.mpr ⟨lo,all _ List.mem_cons_self⟩) (fun b hb => all b (.tail _ hb))

theorem ordered_legal {rows : List Nat} (geo : Geometry rows)
    (ordered : rows.Pairwise (fun x y => card y ≤ card x)) : Legal rows := by
  induction rows with
  | nil => exact .empty
  | cons m rows ih =>
    have tail := (List.pairwise_cons.mp ordered)
    have nd := List.nodup_cons.mp geo.distinct
    have cost : loss (m::rows) = card m * (card m - 1) / 2 - 1 + loss rows := by
      simp only [loss,List.map_cons,List.sum_cons,card]
    have bd := geo.budget
    rw [cost] at bd
    have smaller : Geometry rows :=
      ⟨nd.2,fun q h => geo.bounded q (.tail _ h),fun q h => geo.size q (.tail _ h),
       fun q h r hr => geo.linear q (.tail _ h) r (.tail _ hr),by omega⟩
    have size := geo.size m List.mem_cons_self
    apply Legal.extend (ih smaller tail.2) (geo.bounded _ List.mem_cons_self)
    · intro r hr
      exact geo.linear m List.mem_cons_self r (.tail _ hr) (fun eq => nd.1 (eq ▸ hr))
    · exact fold_max_le _ 3 rows size.1 tail.1
    · exact size.2
    · change loss rows + (card m * (card m - 1) / 2 - 1) ≤ 23
      rw [Nat.add_comm]
      exact bd

/-- Every finite linear family obeying the cardinality and loss bounds has
a legal census order, with the same incidences and no extra points. -/
theorem arrange {rows : List Nat} (geo : Geometry rows) :
    ∃ ordered, rows.Perm ordered ∧ Legal ordered := by
  let cmp : Nat → Nat → Bool := fun a b => decide (card b ≤ card a)
  let ordered := rows.mergeSort cmp
  have perm : rows.Perm ordered := (List.mergeSort_perm rows cmp).symm
  have sorted : ordered.Pairwise (fun x y => card y ≤ card x) := by
    have step (a b c : Nat) (h : cmp a b) (k : cmp b c) : cmp a c := by
      simp only [cmp,decide_eq_true_eq] at h k ⊢
      exact Nat.le_trans k h
    have total (a b : Nat) : cmp a b || cmp b a := by
      simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      exact Nat.le_total _ _
    simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort step total rows
  exact ⟨ordered,perm,ordered_legal (geo.perm perm) sorted⟩

/-- Transfer a census theorem from sorted inputs to arbitrary lists of the same family. -/
theorem of_legal {catalog : Nat → List (List Nat)} {limit : Nat}
    (known : ∀ {zs : List Nat}, Legal zs → zs.Nodup → zs.length ≤ limit →
      ∃ p ∈ catalog zs.length, Equivalent 12 zs p)
    {rows : List Nat} (geo : Geometry rows) (short : rows.length ≤ limit) :
    ∃ p ∈ catalog rows.length, Equivalent 12 rows p := by
  obtain ⟨ordered,perm,legal⟩ := arrange geo
  have same := perm.length_eq
  obtain ⟨p,hp,iso⟩ := known legal (perm.nodup geo.distinct) (same ▸ short)
  exact ⟨p,same.symm ▸ hp,trans (perm_iso perm) iso⟩

theorem cover {rows : List Nat} (geo : Geometry rows) (catalog : Nat → List (List Nat))
    (depth : Nat) (short : rows.length ≤ depth) (start : [] ∈ catalog 0)
    (tables : ∀ i < depth, ∀ p ∈ catalog i, ∃ edges,
      E19CensusAdvance.regular p = true ∧ checked p (catalog (i+1)) edges = true) :
    ∃ p ∈ catalog rows.length, Equivalent 12 rows p := by
  exact of_legal (fun legal nd len => represented catalog depth start tables legal nd len) geo short

end E19CensusOrder

namespace E19PalettePigeonhole

/-- A positive palette of size at least the number of entries separates all
distinct listed masks. Repeated entries and values outside the list are allowed. -/
theorem separate {k : Nat} (positive : 0 < k) (rows : List Nat) (short : rows.length ≤ k) :
    ∃ c : Nat → Fin k, ∀ m ∈ rows, ∀ n ∈ rows, m ≠ n → c m ≠ c n := by
  classical
  let index (m : Nat) := if hm : m ∈ rows then Classical.choose (List.getElem_of_mem hm) else 0
  have spec (m : Nat) (hm : m ∈ rows) :
      ∃ hi : index m < rows.length, rows[index m]'hi = m := by
    dsimp only [index]
    rw [dif_pos hm]
    exact Classical.choose_spec (List.getElem_of_mem hm)
  refine ⟨fun m => ⟨index m % k,Nat.mod_lt _ positive⟩,?_⟩
  intro m hm n hn diff sameColor
  obtain ⟨mi,mm⟩ := spec m hm
  obtain ⟨ni,nn⟩ := spec n hn
  have same := congrArg Fin.val sameColor
  change index m % k = index n % k at same
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le mi short),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ni short)] at same
  have left : rows[index m]? = some m := by rw [List.getElem?_eq_getElem mi,mm]
  have right : rows[index n]? = some n := by rw [List.getElem?_eq_getElem ni,nn]
  exact diff (Option.some.inj (left.symm.trans
    ((congrArg (fun i : Nat => rows[i]?) same).trans right)))

theorem short_classified (rows : List Nat) (short : rows.length ≤ 5) :
    E19PaletteTransport.Classified rows := by
  obtain ⟨c,all⟩ := separate (k := 5) (by decide) rows short
  exact Or.inr (Or.inl ⟨c,fun m hm n hn diff _ => all m hm n hn diff⟩)

/-- Six through eleven are the only ranks requiring geometric or palette certificates. -/
theorem only_six_through_eleven
    (cert : ∀ rows, E19CensusOrder.Geometry rows → 6 ≤ rows.length → rows.length ≤ 11 →
      E19PaletteTransport.Classified rows) (rows : List Nat) (geo : E19CensusOrder.Geometry rows) :
    E19PaletteTransport.Classified rows := by
  by_cases short : rows.length ≤ 5
  · exact short_classified rows short
  · obtain ⟨ordered,p,legal⟩ := E19CensusOrder.arrange geo
    have cap : rows.length ≤ 11 := by
      rw [p.length_eq]
      exact E19CensusBound.length_le_eleven legal
    exact cert rows geo (by omega) cap

end E19PalettePigeonhole

namespace E19PrunedH3Assembly
open E19CensusInduction E19CensusOrder E19PaletteTransport E19Unordered

def ExactAt (rank : Nat) : Prop :=
  ∀ rows : List Nat, Legal rows → rows.Nodup → rows.length = rank → Classified rows

theorem transport {left right : List Nat} (arrow : Equivalent 12 left right)
    (h : Classified right) : Classified left := by
  rcases h with missing | five | ⟨model,code,equiv,verified⟩
  · exact Or.inl (missing_of_equivalent arrow missing)
  · exact Or.inr (Or.inl (coloring_of_equivalent arrow five))
  · exact Or.inr (Or.inr ⟨model,code,E19Unordered.trans arrow equiv,verified⟩)

theorem all_geometry (six : ExactAt 6) (seven : ExactAt 7) (eight : ExactAt 8)
    (nine : ExactAt 9) (ten : ExactAt 10) (eleven : ExactAt 11) :
    ∀ rows : List Nat, Geometry rows → Classified rows := by
  apply E19PalettePigeonhole.only_six_through_eleven
  intro rows geometry lower upper
  obtain ⟨ordered,permutation,legal⟩ := arrange geometry
  have nd := permutation.nodup geometry.distinct
  have lengthEq := permutation.length_eq
  apply transport (equivalent_of_perm permutation)
  have ranks : ordered.length = 6 ∨ ordered.length = 7 ∨ ordered.length = 8 ∨
      ordered.length = 9 ∨ ordered.length = 10 ∨ ordered.length = 11 := by omega
  rcases ranks with a | a | a | a | a | a
  · exact six _ legal nd a
  · exact seven _ legal nd a
  · exact eight _ legal nd a
  · exact nine _ legal nd a
  · exact ten _ legal nd a
  · exact eleven _ legal nd a

end E19PrunedH3Assembly

namespace E19PrunedTail
open E19AutomaticExtension E19LayerWitness E19CensusAdvance E19CensusInduction
open E19CensusInvariants E19Unordered E19IndexedCensus E19SurvivorRouter
open E19SurvivorSafety E19PaletteTransport E19PrunedH3Assembly

/-- The original extension machinery transports a physical line to a candidate of
the current representative. Its child may be used directly as the next
representative, without computing a row-canonical normal form. -/
theorem visit {old p : List Nat} {m : Nat} (iso : Equivalent 12 old p)
    (nd : old.Nodup) (legal : Legal (m :: old)) (regularity : regular p = true) :
    ∃ x ∈ candidates p, Equivalent 12 (m :: old) (x :: p) := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    bne_iff_ne] at regularity
  obtain ⟨⟨⟨modelND,widthLimit⟩,small⟩,packed⟩ := regularity
  cases legal with
  | extend previous bound linear lower upper budget =>
    obtain ⟨sameMin,sameLoss⟩ := numerical_budgets (size_multiset iso nd modelND previous.bounds)
    exact E19TransportExtension.step (width := width p) (minimum := minimum p) (cost := loss p)
      iso bound small packed widthLimit linear (sameMin ▸ lower) upper (sameLoss ▸ budget)

def ClosedTail (p : List Nat) : Prop :=
  regular p = true ∧ ∀ x ∈ candidates p, Classified (x :: p) ∧ regular (x :: p) = true ∧
    ∀ y ∈ candidates (x :: p), Classified (y :: x :: p)

def Tails (active : Bank) : Prop := ∀ p ∈ active.rows, ClosedTail p

theorem route_only {source active : Bank} (split : Routed source active)
    {old : List Nat} (known : Alternative source old) (legal : Legal old) (nd : old.Nodup) :
    Alternative active old := by
  rcases known with safe | ⟨p,hp,iso⟩
  · exact Or.inl safe
  · rcases split p hp with ⟨k,code,cert⟩ | member
    · exact Or.inl (cut_is_safe legal nd iso cert)
    · exact Or.inr ⟨p,member,iso⟩

theorem classify_one {active : Bank} (checked : Tails active) {old : List Nat} {m : Nat}
    (known : Alternative active old) (legal : Legal (m :: old)) (nd : (m :: old).Nodup) :
    Classified (m :: old) := by
  rcases known with safe | ⟨p,hp,iso⟩
  · exact Or.inr (Or.inl (safe [m] legal))
  · have rows := checked p hp
    obtain ⟨x,hx,first⟩ := visit iso (List.nodup_cons.mp nd).2 legal rows.1
    exact E19PrunedH3Assembly.transport first (rows.2 x hx).1

theorem classify_two {active : Bank} (checked : Tails active) {old : List Nat} {m n : Nat}
    (known : Alternative active old) (legal : Legal (n :: m :: old)) (nd : (n :: m :: old).Nodup) :
    Classified (n :: m :: old) := by
  rcases known with safe | ⟨p,hp,iso⟩
  · exact Or.inr (Or.inl (safe [n,m] legal))
  · have rows := checked p hp
    have prev : Legal (m :: old) := by cases legal with | extend h _ _ _ _ _ => exact h
    have firstND := (List.nodup_cons.mp nd).2
    obtain ⟨x,hx,first⟩ := visit iso (List.nodup_cons.mp firstND).2 prev rows.1
    have child := rows.2 x hx
    obtain ⟨y,hy,second⟩ := visit first firstND legal child.2.1
    exact E19PrunedH3Assembly.transport second (child.2.2 y hy)

def AtNine (bank : Bank) : Prop :=
  ∀ rows : List Nat, Legal rows → rows.Nodup → rows.length = 9 → Alternative bank rows

theorem exact_ten {bank : Bank} (known : AtNine bank) (checked : Tails bank) : ExactAt 10 := by
  intro rows legal nd size
  cases rows with
  | nil => simp at size
  | cons m tail =>
    have prev : Legal tail := by cases legal with | extend h _ _ _ _ _ => exact h
    have nine : tail.length = 9 := by simp only [List.length_cons] at size; omega
    exact classify_one checked (known tail prev (List.nodup_cons.mp nd).2 nine) legal nd

theorem exact_eleven {bank : Bank} (known : AtNine bank) (checked : Tails bank) : ExactAt 11 := by
  intro rows legal nd size
  cases rows with
  | nil => simp at size
  | cons n tail =>
    cases tail with
    | nil => simp at size
    | cons m old =>
      have prev : Legal (m :: old) := by cases legal with | extend h _ _ _ _ _ => exact h
      have before : Legal old := by cases prev with | extend h _ _ _ _ _ => exact h
      have nine : old.length = 9 := by simp only [List.length_cons] at size; omega
      have firstND := (List.nodup_cons.mp nd).2
      exact classify_two checked (known old before (List.nodup_cons.mp firstND).2 nine) legal nd

end E19PrunedTail

namespace E19ProceduralCensus
open E19CensusInduction E19LayerWitness E19CensusAdvance E19PrunedTail E19Unordered
open E19PaletteTransport E19SurvivorRouter E19SurvivorSafety

abbrev Family := List Nat
abbrev Pool := List Family

def lexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a = b then lexLE xs ys else decide (a < b)

private def skipSame (last : Family) : Pool → Pool
  | [] => []
  | next :: rest =>
    if next = last then skipSame next rest else next :: skipSame next rest

private theorem kept_after {q : Family} (xs : Pool) (last : Family) (member : q ∈ xs) :
    q = last ∨ q ∈ skipSame last xs := by
  induction xs generalizing last with
  | nil => simp at member
  | cons head tail ih =>
    by_cases same : head = last
    · rcases List.mem_cons.mp member with equal | other
      · exact Or.inl (equal.trans same)
      · rcases ih head other with equal | kept
        · exact Or.inl (equal.trans same)
        · exact Or.inr (by simpa only [skipSame,if_pos same] using kept)
    · apply Or.inr
      simp only [skipSame,if_neg same,List.mem_cons]
      rcases List.mem_cons.mp member with equal | other
      · exact Or.inl equal
      · exact ih head other

private def compress : Pool → Pool
  | [] => []
  | first :: rest => first :: skipSame first rest

private theorem kept_compress {q : Family} {xs : Pool} (member : q ∈ xs) : q ∈ compress xs := by
  cases xs with
  | nil => simp at member
  | cons head tail =>
    change q ∈ head :: skipSame head tail
    apply List.mem_cons.mpr
    rcases List.mem_cons.mp member with equal | more
    · exact Or.inl equal
    · exact kept_after tail head more

/-- Counting or canonical ordering is unnecessary to justify deduplication.
Every member of the original list occurs in the compact generated pool. -/
def dedup (xs : Pool) : Pool := compress (xs.mergeSort lexLE)

theorem kept {p : Family} {xs : Pool} (h : p ∈ xs) : p ∈ dedup xs :=
  kept_compress ((List.mergeSort_perm xs lexLE).mem_iff.mpr h)

/-- If the proposed permutation ever fails an executable incidence check,
the original representative is retained. Hence orbit coverage has no
assumption about the implementation of the ordering heuristic. -/
def child (order : Family → Family) (parent : Family) (x : Nat) : Family :=
  let keys := order (x :: parent)
  let target := reconstruct keys
  if valid parent [target] ⟨x,keys⟩ then target else x :: parent

theorem child_equivalent (order : Family → Family) (p : Family) (x : Nat) :
    Equivalent 12 (x :: p) (child order p x) := by
  unfold child
  dsimp only
  split
  · rename_i ok
    exact (edge_sound ok).2
  · exact equivalent_of_perm (List.Perm.refl _)

def cut (hint : Family → Nat × Nat) (p : Family) : Bool := allowsCut p (hint p).1 (hint p).2

def children (order : Family → Family) (hint : Family → Nat × Nat) (p : Family) : Pool :=
  if cut hint p then [] else (candidates p).map (child order p)

def step (order : Family → Family) (hint : Family → Nat × Nat) (source : Pool) : Pool :=
  dedup (source.flatMap (children order hint))

def Alternative (source : Pool) (old : Family) : Prop :=
  SafePrefix old ∨ ∃ p ∈ source, Equivalent 12 old p

theorem advance {order : Family → Family} {hint : Family → Nat × Nat} {source : Pool}
    (regularity : ∀ p ∈ source, regular p = true) {old : Family} {m : Nat}
    (known : Alternative source old) (legal : Legal (m :: old)) (nd : (m :: old).Nodup) :
    Alternative (step order hint source) (m :: old) := by
  rcases known with safe | ⟨p,hp,iso⟩
  · exact Or.inl (safe_cons safe m)
  · have oldND := (List.nodup_cons.mp nd).2
    by_cases prune : cut hint p = true
    · have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      exact Or.inl (safe_cons (cut_is_safe before oldND iso prune) m)
    · obtain ⟨x,inside,transferred⟩ := visit iso oldND legal (regularity p hp)
      have membership : child order p x ∈ children order hint p := by
        simp only [children,if_neg prune]
        exact List.mem_map.mpr ⟨x,inside,rfl⟩
      exact Or.inr ⟨child order p x,kept (List.mem_flatMap.mpr ⟨p,hp,membership⟩),
        E19Unordered.trans transferred (child_equivalent order p x)⟩

def pool (order : Family → Family) (hint : Family → Nat × Nat) : Nat → Pool
  | 0 => [[]]
  | k+1 => step order hint (pool order hint k)

theorem original {order : Family → Family} {hint : Family → Nat × Nat} {k : Nat}
    (regularity : ∀ j < k, ∀ p ∈ pool order hint j, regular p = true)
    (rows : Family) (legal : Legal rows) (nd : rows.Nodup) (size : rows.length = k) :
    Alternative (pool order hint k) rows := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => exact Or.inr ⟨[],by simp [pool],equivalent_of_perm (List.Perm.refl _)⟩
    | cons m tail => simp at size
  | succ k ih =>
    cases rows with
    | nil => simp at size
    | cons m old =>
      have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      have smaller : old.length = k := by simpa only [List.length_cons,Nat.succ.injEq] using size
      exact advance (regularity k (Nat.lt_succ_self k))
        (ih (fun j hj => regularity j (Nat.lt_succ_of_lt hj)) old before (List.nodup_cons.mp nd).2 smaller) legal nd

end E19ProceduralCensus

namespace E19ProceduralOrder
open E19ProceduralCensus E19MaskKey E19LayerWitness

def decimal (n : Nat) : List Nat :=
  if n < 10 then [48+n] else [48+n/10,48+n%10]

private def adjacentDigits : List Nat → List Nat
  | [] => []
  | [x] => decimal x
  | x :: y :: rest => decimal x ++ 44 :: adjacentDigits (y :: rest)

def signature (base : Nat) (neighbors : List Nat) : List Nat :=
  decimal base ++ 58 :: adjacentDigits (neighbors.mergeSort (fun a b => decide (a ≤ b)))

def rank (signatures : List (List Nat)) : List Nat :=
  let sorted := (signatures.mergeSort lexLE).eraseDups
  signatures.map sorted.idxOf

def atNat (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

def refine (rows : Family) (w : Nat) : Nat → Nat → List Nat → List Nat → List Nat
  | 0,_,rowColors,_ => rowColors
  | fuel+1,previous,rowColors,siteColors =>
    let indices := List.range rows.length
    let sites := List.range w
    let nextRows := rank (indices.map fun i =>
      signature (atNat rowColors i) ((sites.filter fun v => (atNat rows i).testBit v).map (atNat siteColors)))
    let nextSites := rank (sites.map fun v =>
      signature (atNat siteColors v) ((indices.filter fun i => (atNat rows i).testBit v).map (atNat nextRows)))
    let count := nextRows.eraseDups.length + nextSites.eraseDups.length
    if count == previous then nextRows else refine rows w fuel count nextRows nextSites

private def insertPositions (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: ((insertPositions x ys).map (y :: ·))

private def arrangements : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (arrangements xs).flatMap (insertPositions x)

def rowOrders (groups : List (List Nat)) : List (List Nat) :=
  groups.foldr (fun group tails => (arrangements group).flatMap fun fragment =>
    tails.map (fragment ++ ·)) [[]]

def score (rows : Family) (w : Nat) : List Nat :=
  ((List.range w).map fun v => key v rows).mergeSort (fun a b => decide (a ≤ b))

/-- Refine the two incidence partitions and compare the sorted column
signatures within all tied row groups. The computed order is independently
checked on use by E19ProceduralCensus.child. -/
def order (rows : Family) : Family :=
  let w := width rows
  let indices := List.range rows.length
  let classes := refine rows w 25 0 (List.replicate rows.length 0) (List.replicate w 0)
  let labels := (classes.mergeSort (fun a b => decide (a ≤ b))).eraseDups
  let groups := labels.map fun c => (indices.filter fun i => atNat classes i == c).map (atNat rows)
  let options := rowOrders groups
  match options with
  | [] => rows
  | first :: rest =>
    (rest.foldl (fun current candidate =>
      let next := score candidate w
      if lexLE next current.1 then (next,candidate) else current) (score first w,first)).2

end E19ProceduralOrder

namespace E19TripleParents
open E19CensusInduction E19CensusBound E19LayerWitness E19AutomaticExtension

def Triples (rows : List Nat) : Prop := ∀ m ∈ rows, (points m).length = 3

private theorem sizes {rows : List Nat} (legal : Legal rows) :
    ∀ m ∈ rows, 3 ≤ (points m).length ∧ (points m).length < 6 := by
  induction legal with
  | empty => simp
  | extend _ _ _ lower upper _ ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | tail
    · exact ⟨Nat.le_trans (minimum_three _) lower,upper⟩
    · exact ih m tail

private theorem charged (s : Nat) {rows : List Nat} {m : Nat} (member : m ∈ rows)
    (eq : (points m).length = s) : 0 < ofSize s rows := by
  induction rows with
  | nil => simp at member
  | cons h t ih =>
    rcases List.mem_cons.mp member with same | more
    · subst h
      simp [ofSize,List.countP_cons,eq]
    · have pos := ih more
      simp only [ofSize,List.countP_cons] at *
      omega

private theorem max_start (rows : List Nat) (n : Nat) :
    n ≤ rows.foldl (fun a m => max a (points m).length) n := by
  induction rows generalizing n with
  | nil => exact Nat.le_refl _
  | cons h t ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem max_member {m : Nat} (n : Nat) {rows : List Nat} (member : m ∈ rows) :
    (points m).length ≤ rows.foldl (fun a b => max a (points b).length) n := by
  induction rows generalizing n with
  | nil => simp at member
  | cons h t ih =>
    rcases List.mem_cons.mp member with same | more
    · subst h
      exact Nat.le_trans (Nat.le_max_right _ _) (max_start t _)
    · exact ih _ more

/-- Nine or more legal rows can have at most one nontriple. The arrival order
puts that row at the head, so deleting the head leaves only triples. -/
theorem tail {head : Nat} {old : List Nat} (legal : Legal (head :: old))
    (many : 9 ≤ (head :: old).length) : Triples old := by
  have prof := profile legal
  have atMost : ofSize 4 (head :: old) ≤ 1 := by omega
  have noFive : ofSize 5 (head :: old) = 0 := by omega
  have headRange := sizes legal head List.mem_cons_self
  have lower : minimum old ≤ (points head).length := by
    cases legal with | extend _ _ _ h _ _ => exact h
  intro m hm
  have range := sizes legal m (List.mem_cons_of_mem head hm)
  by_contra wrong
  have large : 4 ≤ (points m).length := by omega
  have headLarge := Nat.le_trans large (Nat.le_trans (max_member 3 hm) lower)
  have smaller : (points m).length ≠ 5 := by
    intro five
    have hit := charged 5 (List.mem_cons_of_mem head hm) five
    omega
  have headSmall : (points head).length ≠ 5 := by
    intro five
    have hit := charged 5 (rows := head :: old) List.mem_cons_self five
    omega
  have four : (points m).length = 4 := by omega
  have top : (points head).length = 4 := by omega
  have prior := charged 4 hm four
  have counted : ofSize 4 (head :: old) = ofSize 4 old + 1 := by
    simp [ofSize,List.countP_cons,top]
  omega

end E19TripleParents

namespace E19RestrictedCensus
open E19ProceduralCensus E19CensusInduction E19LayerWitness E19CensusAdvance E19PrunedTail
open E19AutomaticExtension E19TransportExtension E19Unordered E19PaletteTransport

def eligible (rule : Nat → Bool) (rows : Family) : Prop :=
  ∀ m ∈ rows, rule (points m).length = true

/-- An incidence equivalence preserves eligibility of every individual line
without requiring a canonical order or an independently checked length. -/
theorem transport {rule : Nat → Bool} {old model : Family} (iso : Equivalent 12 old model)
    (bounded : ∀ m ∈ old, m < 2^12) (ok : eligible rule old) : eligible rule model := by
  obtain ⟨f,g,gf,fg,fix,_,backward⟩ := iso
  intro n hn
  obtain ⟨m,hm,pair⟩ := backward n hn
  have equal : move g m = n := by
    apply Nat.eq_of_testBit_eq
    intro y
    rw [move_bit gf fix (bounded m hm)]
    simpa only [fg] using pair (g y)
  rw [←equal,move_size gf fg fix (bounded m hm)]
  exact ok m hm

def children (rule : Nat → Bool) (p : Family) : Pool :=
  ((candidates p).filter fun x => rule (points x).length).map
    (E19ProceduralCensus.child E19ProceduralOrder.order p)

def models (rule : Nat → Bool) : Nat → Pool
  | 0 => [[]]
  | n+1 => dedup ((models rule n).flatMap (children rule))

theorem original {rule : Nat → Bool} {k : Nat}
    (regularity : ∀ j < k, ∀ p ∈ models rule j, regular p = true)
    (rows : Family) (legal : Legal rows) (nd : rows.Nodup) (size : rows.length = k)
    (shape : eligible rule rows) :
    ∃ p ∈ models rule k, Equivalent 12 rows p := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => exact ⟨[],by simp [models],equivalent_of_perm (List.Perm.refl _)⟩
    | cons h t => simp at size
  | succ k ih =>
    cases rows with
    | nil => simp at size
    | cons m old =>
      have lower : old.length = k := by simpa only [List.length_cons,Nat.succ.injEq] using size
      have prev : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      have oldND := (List.nodup_cons.mp nd).2
      obtain ⟨p,hp,iso⟩ := ih (fun j hj => regularity j (Nat.lt_succ_of_lt hj)) old prev oldND lower
        (fun a ha => shape a (List.mem_cons_of_mem m ha))
      obtain ⟨x,hx,moved⟩ := visit iso oldND legal (regularity k (Nat.lt_succ_self k) p hp)
      have shapeX := transport moved legal.bounds shape x List.mem_cons_self
      let target := E19ProceduralCensus.child E19ProceduralOrder.order p x
      have member : target ∈ children rule p :=
        List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,shapeX⟩,rfl⟩
      exact ⟨target,kept (List.mem_flatMap.mpr ⟨p,hp,member⟩),
        E19Unordered.trans moved (child_equivalent _ p x)⟩

def anySize (_ : Nat) : Bool := true
def onlyThree (s : Nat) : Bool := s == 3

theorem triple_eligible {old : Family} (triples : E19TripleParents.Triples old) :
    eligible onlyThree old := fun m hm => beq_iff_eq.mpr (triples m hm)

end E19RestrictedCensus

namespace E19TwoPassGreedy

/-- The uncolored value is 12. The domain lists the available labels in its low twelve bits. -/
structure Slot where
  mask : Nat
  domain : Nat
  free : Nat
  color : Nat

def countBits : Nat → Nat → Nat
  | 0,_ => 0
  | fuel+1,m => if m == 0 then 0 else 1 + countBits fuel (m &&& (m-1))

def initial (m : Nat) : Slot :=
  let d := 4095 ^^^ (m &&& 4095)
  ⟨m,d,countBits 12 d,12⟩

/-- Ties use the first row in the list. -/
def pick : List Slot → Option Slot
  | [] => none
  | s :: rest =>
    let other := pick rest
    if s.color != 12 then other else
      match other with
      | none => some s
      | some t => if s.free ≤ t.free then some s else some t

def mark (chosen : Slot) (c : Nat) (s : Slot) : Slot :=
  if s.mask == chosen.mask then {s with color := c}
  else if s.color == 12 && (s.mask &&& chosen.mask) != 0 && s.domain.testBit c then
    {s with domain := s.domain ^^^ (2^c), free := s.free-1}
  else s

def fill (priority : List Nat) : Nat → List Slot → Option (List Slot)
  | 0,slots => some slots
  | fuel+1,slots =>
    match pick slots with
    | none => some slots
    | some chosen =>
      match priority.find? chosen.domain.testBit with
      | none => none
      | some c => fill priority fuel (slots.map (mark chosen c))

def word (slots : List Slot) : Nat :=
  ((slots.map Slot.color) ++ List.range 12).foldr (fun c rest => c + 16*rest) 0

def ordered (rows : List Nat) : List Nat := rows.mergeSort (fun a b => decide (a ≤ b))

def generate (large : List Nat) : Option Nat :=
  let full := E19Packed.keys large
  let ordinary := (full.take (full.length-12)).map initial
  let first := List.range 12
  match fill first ordinary.length ordinary with
  | some slots => some (word slots)
  | none => (fill (first.map fun i => (7*i)%12) ordinary.length ordinary).map word

/-- Verify the generated digits against the original, independently sound palette predicate. -/
def accepts (rows : List Nat) : Bool :=
  let large := ordered rows
  match generate large with
  | some c => E19Packed.Fast.quick 12 (large,c)
  | none => false

private theorem scan_mono {lo hi : Nat} (le : lo ≤ hi) (xs : List E19Packed.Fast.Row) (used : Nat → Nat)
    (ok : E19Packed.Fast.scan lo xs used = true) : E19Packed.Fast.scan hi xs used = true := by
  induction xs generalizing used with
  | nil => rfl
  | cons a xs ih =>
    have allFacts : a.2 < lo ∧ (used a.2 &&& a.1) = 0 ∧
        E19Packed.Fast.scan lo xs (E19Packed.Fast.mark used a) = true := by
      simpa only [E19Packed.Fast.scan,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using ok
    simp only [E19Packed.Fast.scan,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]
    exact ⟨Nat.lt_of_lt_of_le allFacts.1 le,allFacts.2.1,ih _ allFacts.2.2⟩

theorem sound {rows : List Nat} (checked : accepts rows = true) :
    ∃ c, rows.Perm (ordered rows) ∧ E19Packed.good 12 (ordered rows,c) = true ∧
      E19Packed.good 13 (ordered rows,c) = true := by
  cases generated : generate (ordered rows) with
  | none => simp [accepts,generated] at checked
  | some c =>
    have twelve : E19Packed.Fast.quick 12 (ordered rows,c) = true := by
      simpa only [accepts,generated] using checked
    have thirteen : E19Packed.Fast.quick 13 (ordered rows,c) = true :=
      scan_mono (by decide : 12 ≤ 13) _ _ twelve
    exact ⟨c,(List.mergeSort_perm rows _).symm,E19Packed.Fast.quick_sound _ _ twelve,
      E19Packed.Fast.quick_sound _ _ thirteen⟩

end E19TwoPassGreedy

namespace E19DisjointTriples

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Two shared distinct sites would violate linearity. -/
private theorem equal_of_two {F : Finset (Finset α)}
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    {A B : Finset α} (ha : A∈F) (hb : B∈F) {x y : α} (xy : x≠y)
    (ax : x∈A) (bx : x∈B) (ay : y∈A) (by' : y∈B) : A=B := by
  by_contra ne
  exact xy (Finset.card_le_one.mp (linear A ha B hb ne) x (Finset.mem_inter.mpr ⟨ax,bx⟩)
    y (Finset.mem_inter.mpr ⟨ay,by'⟩))

/-- Lines through x inject into a transverse triple by their intersection.
This controls every point of an intersecting family without a common point. -/
private theorem star_le {F : Finset (Finset α)}
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (meets : ∀ A∈F, ∀ B∈F, ∃ p∈A, p∈B)
    (x : α) {B : Finset α} (hb : B∈F) (miss : x∉B) :
    (F.filter (fun A => x∈A)).card ≤ B.card := by
  classical
  let S:=F.filter (fun A => x∈A)
  have hit (A : S) : ∃ p∈A.val, p∈B :=
    meets A.val (Finset.mem_filter.mp A.property).1 B hb
  let pick (A : S) : B := ⟨Classical.choose (hit A),(Classical.choose_spec (hit A)).2⟩
  apply Finset.card_le_card_of_injective (f:=pick)
  intro A C eq
  have ac : (pick A).val=(pick C).val := congrArg Subtype.val eq
  have pA : (pick A).val∈A.val := (Classical.choose_spec (hit A)).1
  have pC : (pick A).val∈C.val := by rw [ac];exact (Classical.choose_spec (hit C)).1
  have distinct : x≠(pick A).val := by
    intro e
    apply miss
    rw [e]
    exact (pick A).property
  have aa := Finset.mem_filter.mp A.property
  have cc := Finset.mem_filter.mp C.property
  exact Subtype.ext (equal_of_two linear aa.1 cc.1 distinct aa.2 cc.2 pA pC)

/-- With a common site, the other two sites of each triple form disjoint petals. -/
private theorem pencil_bound {F : Finset (Finset α)} {S : Finset α}
    (inside : ∀ A∈F, A⊆S) (triple : ∀ A∈F, A.card=3)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (x : α) (common : ∀ A∈F, x∈A) :
    2*F.card ≤ (S.erase x).card := by
  classical
  have dis : (F : Set (Finset α)).PairwiseDisjoint (fun A => A.erase x) := by
    intro A ha B hb ne
    apply Finset.disjoint_left.mpr
    intro y ay by'
    have a := Finset.mem_erase.mp ay
    have b := Finset.mem_erase.mp by'
    exact ne (equal_of_two linear ha hb a.1.symm (common A ha) (common B hb) a.2 b.2)
  have sub : (F.biUnion fun A => A.erase x) ⊆ S.erase x := by
    intro y hy
    obtain ⟨A,ha,h⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,inside A ha (Finset.mem_erase.mp h).2⟩
  calc
    2*F.card = ∑ _A∈F, (2:ℕ) := by simp [Nat.mul_comm]
    _ = ∑ A∈F, (A.erase x).card := Finset.sum_congr rfl (fun A h => by
      rw [Finset.card_erase_of_mem (common A h),triple A h])
    _ = (F.biUnion fun A => A.erase x).card := (Finset.card_biUnion dis).symm
    _ ≤ (S.erase x).card := Finset.card_le_card sub

private theorem count_through_triple {F : Finset (Finset α)} {B : Finset α} (hb : B∈F)
    (three : B.card=3) (meets : ∀ A∈F, ∀ C∈F, ∃ p∈A, p∈C)
    (star : ∀ x∈B, (F.filter fun A => x∈A).card≤3) : F.card≤7 := by
  classical
  let neighbors (x : α) := (F.filter (fun A => x∈A)).erase B
  have small (x : α) (hx : x∈B) : (neighbors x).card≤2 := by
    have h:=star x hx
    dsimp [neighbors]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb,hx⟩)]
    omega
  have sub : F.erase B ⊆ B.biUnion neighbors := by
    intro A h
    have a := Finset.mem_erase.mp h
    obtain ⟨x,xb,xa⟩ := meets B hb A a.2
    exact Finset.mem_biUnion.mpr ⟨x,xb,Finset.mem_erase.mpr ⟨a.1,Finset.mem_filter.mpr ⟨a.2,xa⟩⟩⟩
  have bound : (F.erase B).card≤6 := calc
    _ ≤ (B.biUnion neighbors).card := Finset.card_le_card sub
    _ ≤ ∑ x∈B,(neighbors x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x∈B, (2:ℕ) := Finset.sum_le_sum small
    _ = 6 := by simp [three]
  have erase := Finset.card_erase_add_one hb
  omega

/-- An intersecting linear family of triples without a common point has
at most seven members. Choose one triple and count the other triples meeting it. -/
private theorem nonpencil_bound {F : Finset (Finset α)}
    (triple : ∀ A∈F, A.card=3)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (meets : ∀ A∈F, ∀ B∈F, ∃ p∈A, p∈B)
    (nocenter : ¬∃ x, ∀ A∈F, x∈A) (nonempty : F.Nonempty) :
    F.card≤7 := by
  classical
  obtain ⟨B,hb⟩ := nonempty
  apply count_through_triple hb (triple B hb) meets
  intro x _
  have miss : ∃ A∈F, x∉A := by
    by_contra! h
    exact nocenter ⟨x,h⟩
  obtain ⟨A,ha,notx⟩ := miss
  exact (star_le linear meets x ha notx).trans (triple A ha).le

/-- Eight linear triples on at most twelve sites contain two disjoint triples. -/
theorem disjoint_of_eight {F : Finset (Finset α)} {S : Finset α}
    (sites : S.card≤12) (inside : ∀ A∈F, A⊆S)
    (triple : ∀ A∈F, A.card=3)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1) (eight : 8≤F.card) :
    ∃ A∈F, ∃ B∈F, A≠B ∧ Disjoint A B := by
  classical
  by_contra failed
  have meet (A : Finset α) (ha : A∈F) (B : Finset α) (hb : B∈F) : ∃ p∈A, p∈B := by
    by_cases eq : A=B
    · subst B
      have nonempty : A.Nonempty := Finset.card_pos.mp (by have size:=triple A ha; omega)
      obtain ⟨p,hp⟩ := nonempty
      exact ⟨p,hp,hp⟩
    · by_contra! empty
      apply failed
      refine ⟨A,ha,B,hb,eq,Finset.disjoint_left.mpr ?_⟩
      intro x hx hy
      exact empty x hx hy
  by_cases center : ∃ x, ∀ A∈F, x∈A
  · obtain ⟨x,common⟩ := center
    have bound := (pencil_bound inside triple linear x common).trans Finset.card_erase_le
    omega
  · have bound := nonpencil_bound triple linear meet center (Finset.card_pos.mp (by omega))
    omega

/-- Each nontriple costs at least five pair replacements, whereas each triple
costs two. Thus nine large blocks within budget 23 include at least eight triples. -/
theorem triple_penalty {F : Finset (Finset α)} (large : ∀ A∈F, 3≤A.card) :
    5*F.card ≤ (∑ A∈F, A.card.choose 2-1)+3*(F.filter fun A => A.card=3).card := by
  classical
  let T:=F.filter fun A => A.card=3
  have localCost (A : Finset α) (ha : A∈F) :
      5 ≤ (A.card.choose 2-1)+(if A.card=3 then 3 else 0) := by
    by_cases equal : A.card=3
    · rw [if_pos equal,equal] <;> decide
    · rw [if_neg equal]
      have lo := large A ha
      have h := Nat.choose_le_choose 2 (show 4≤A.card by omega)
      change 6≤A.card.choose 2 at h
      omega
  have paid : 5*F.card ≤ (∑ A∈F,A.card.choose 2-1)+3*T.card := calc
    _ = ∑ _A∈F,(5:ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ A∈F,((A.card.choose 2-1)+(if A.card=3 then 3 else 0)) := Finset.sum_le_sum localCost
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      calc
        _ = ∑ _A∈T,(3:ℕ) := by simp only [T,Finset.sum_filter]
        _ = _ := by simp [Nat.mul_comm]
  exact paid

theorem triples_within_budget {F : Finset (Finset α)}
    (large : ∀ A∈F, 3≤A.card) (budget : (∑ A∈F, A.card.choose 2-1)≤23)
    (nine : 9≤F.card) : 8≤(F.filter fun A => A.card=3).card := by
  have paid := triple_penalty large
  omega

theorem all_triples_of_eleven {F : Finset (Finset α)}
    (large : ∀ A∈F, 3≤A.card) (budget : (∑ A∈F, A.card.choose 2-1)≤23)
    (eleven : F.card=11) : ∀ A∈F, A.card=3 := by
  have paid := triple_penalty large
  have cap := Finset.card_filter_le F (fun A => A.card=3)
  have equal : (F.filter fun A => A.card=3).card=F.card := by omega
  exact Finset.card_filter_eq_iff.mp equal

theorem disjoint_within_budget {F : Finset (Finset α)} {S : Finset α}
    (sites : S.card≤12) (inside : ∀ A∈F, A⊆S)
    (large : ∀ A∈F, 3≤A.card)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (budget : (∑ A∈F, A.card.choose 2-1)≤23) (nine : 9≤F.card) :
    ∃ A∈F, ∃ B∈F, A.card=3 ∧ B.card=3 ∧ A≠B ∧ Disjoint A B := by
  let T := F.filter fun A => A.card=3
  have eight : 8≤T.card := triples_within_budget large budget nine
  obtain ⟨A,ha,B,hb,ne,dis⟩ := disjoint_of_eight (F:=T) sites
    (fun A h => inside A (Finset.mem_filter.mp h).1)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun A h B j => linear A (Finset.mem_filter.mp h).1 B (Finset.mem_filter.mp j).1) eight
  exact ⟨A,(Finset.mem_filter.mp ha).1,B,(Finset.mem_filter.mp hb).1,
    (Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2,ne,dis⟩

/-- Six triples already force the absence of a common site on at most twelve
sites. If eight arbitrary large blocks were pairwise intersecting, all their
point degrees would then be at most three, using an avoiding triple. -/
theorem some_disjoint_of_six_triples {F : Finset (Finset α)} {S : Finset α}
    (sites : S.card≤12) (inside : ∀ A∈F, A⊆S)
    (large : ∀ A∈F, 3≤A.card)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (six : 6≤(F.filter fun A => A.card=3).card) (eight : 8≤F.card) :
    ∃ A∈F, ∃ B∈F, A≠B ∧ Disjoint A B := by
  classical
  let T:=F.filter fun A => A.card=3
  have size : 6≤T.card := six
  obtain ⟨B,hb⟩ := Finset.card_pos.mp (show 0<T.card by omega)
  have b:=Finset.mem_filter.mp hb
  have avoid (x : α) : ∃ A∈T, x∉A := by
    by_contra! common
    have petal := pencil_bound (F:=T) (fun A h => inside A (Finset.mem_filter.mp h).1)
      (fun A h => (Finset.mem_filter.mp h).2)
      (fun A h C j => linear A (Finset.mem_filter.mp h).1 C (Finset.mem_filter.mp j).1) x common
    have xs := inside B b.1 (common B hb)
    have erase := Finset.card_erase_add_one xs
    omega
  by_contra failed
  have meets (A : Finset α) (ha : A∈F) (C : Finset α) (hc : C∈F) : ∃ p∈A, p∈C := by
    by_cases same : A=C
    · subst C
      obtain ⟨p,h⟩ := Finset.card_pos.mp (show 0<A.card by have n:=large A ha; omega)
      exact ⟨p,h,h⟩
    · by_contra! empty
      apply failed
      refine ⟨A,ha,C,hc,same,Finset.disjoint_left.mpr ?_⟩
      intro x hx hy
      exact empty x hx hy
  have cap := count_through_triple b.1 b.2 meets (fun x _ => by
    obtain ⟨A,ha,xmiss⟩ := avoid x
    have data:=Finset.mem_filter.mp ha
    exact (star_le linear meets x data.1 xmiss).trans data.2.le)
  omega

theorem disjoint_at_eight {F : Finset (Finset α)} {S : Finset α}
    (sites : S.card≤12) (inside : ∀ A∈F, A⊆S) (large : ∀ A∈F, 3≤A.card)
    (linear : ∀ A∈F, ∀ B∈F, A≠B → (A∩B).card≤1)
    (budget : (∑ A∈F, A.card.choose 2-1)≤23) (eight : 8≤F.card) :
    ∃ A∈F, ∃ B∈F, A≠B ∧ Disjoint A B := by
  apply some_disjoint_of_six_triples sites inside large linear _ eight
  have bound:=triple_penalty large
  omega

end E19DisjointTriples

/-! Pulling an explicit coloring of a canonical block family back to a finite linear space. -/
namespace E19Certificate

abbrev Point := Fin 13
abbrev Block := Finset Point
abbrev Family := Finset Block

def large (L : Family) : Family := L.filter fun b => 3 ≤ b.card

/-- Add every two-point block that is not covered by a large line. -/
def completion (S : Family) : Family :=
  S ∪ Finset.univ.filter (fun b : Block => b.card = 2 ∧ ∀ a ∈ S, ¬ b ⊆ a)

private theorem mem_large {L : Family} {a : Block} :
    a ∈ large L ↔ a ∈ L ∧ 3 ≤ a.card := Finset.mem_filter

private theorem clash {L : Family}
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Block} (ha : a ∈ L) (hb : b ∈ L) (two : a.card = 2)
    (big : 3 ≤ b.card) : ¬ a ⊆ b := by
  intro sub
  have ne : a ≠ b := by
    intro eq
    rw [eq] at two
    omega
  have bound := linear a ha b hb ne
  rw [Finset.inter_eq_left.mpr sub,two] at bound
  omega

theorem completion_large {L : Family}
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    completion (large L) = L := by
  classical
  ext a
  constructor
  · intro ha
    rcases Finset.mem_union.mp ha with h | h
    · exact (mem_large.mp h).1
    obtain ⟨two,free⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp two
    obtain ⟨b,hb,hi,hj⟩ := cover i j ne
    have sub : a ⊆ b := by
      rw [eq]
      exact Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩
    by_cases big : 3 ≤ b.card
    · exact False.elim (free b (mem_large.mpr ⟨hb,big⟩) sub)
    · have same : a = b := Finset.eq_of_subset_of_card_le sub (by omega)
      exact same.symm ▸ hb
  · intro ha
    by_cases big : 3 ≤ a.card
    · exact Finset.mem_union_left _ (mem_large.mpr ⟨ha,big⟩)
    · have lo := minimum a ha
      have two : a.card = 2 := by omega
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,fun b hb =>
        clash linear ha (mem_large.mp hb).1 two (mem_large.mp hb).2⟩

private theorem reflects_subset (e : Point ↪ Point) {a b : Block}
    (h : a.map e ⊆ b.map e) : a ⊆ b := by
  intro v hv
  have image : e v ∈ b.map e := h (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
  obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp image
  exact e.injective eq ▸ hw

theorem mapped_mem (e : Point ↪ Point) {L S : Family}
    (form : (large L).image (fun b => b.map e) = S)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a : Block} (ha : a ∈ L) : a.map e ∈ completion S := by
  classical
  subst S
  by_cases big : 3 ≤ a.card
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,mem_large.mpr ⟨ha,big⟩,rfl⟩)
  · have lo := minimum a ha
    have two : a.card = 2 := by omega
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · simpa using two
    · intro u hu sub
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact clash linear ha (mem_large.mp hv).1 two (mem_large.mp hv).2 (reflects_subset e sub)

def decode (mask : ℕ) : Block := Finset.univ.filter fun v : Point => mask.testBit v.val

/-- Coverage is tested only on the supplied large lines and at most 78 unordered pairs. -/
theorem cover_completion {k : ℕ} {S : Family} (rows : Finset (ℕ × Fin k))
    (big : ∀ b ∈ S, ∃ t ∈ rows, decode t.1 = b)
    (pairs : ∀ i j : Point, i < j → (∀ a ∈ S, ¬ ({i,j} : Block) ⊆ a) →
      ∃ t ∈ rows, decode t.1 = {i,j}) :
    ∀ b ∈ completion S, ∃ t ∈ rows, decode t.1 = b := by
  intro b hb
  rcases Finset.mem_union.mp hb with h | h
  · exact big b h
  obtain ⟨two,free⟩ := (Finset.mem_filter.mp h).2
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp two
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact pairs i j lt free
  · have swap : ({j,i} : Block) = {i,j} := Finset.pair_comm _ _
    obtain ⟨t,ht,eq⟩ := pairs j i gt (by rwa [swap])
    exact ⟨t,ht,eq.trans swap⟩

/-- The table need only cover each block; the proof never assumes that masks or rows are unique. -/
theorem color_of_table {k : ℕ} (e : Point ↪ Point) {L S : Family}
    (form : (large L).image (fun b => b.map e) = S)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (rows : Finset (ℕ × Fin k))
    (covered : ∀ b ∈ completion S, ∃ t ∈ rows, decode t.1 = b)
    (sound : ∀ t ∈ rows, ∀ u ∈ rows, t.2 = u.2 → t.1 ≠ u.1 →
      Disjoint (decode t.1) (decode u.1)) :
    ∃ c : L → Fin k, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have rep (A : L) := covered (A.val.map e) (mapped_mem e form minimum linear A.property)
  let row (A : L) := Classical.choose (rep A)
  have spec (A : L) : row A ∈ rows ∧ decode (row A).1 = A.val.map e :=
    Classical.choose_spec (rep A)
  refine ⟨fun A => (row A).2,?_⟩
  intro A B different meet sameColor
  have differentKeys : (row A).1 ≠ (row B).1 := by
    intro eq
    have sameMap := (spec A).2.symm.trans ((congrArg decode eq).trans (spec B).2)
    exact different (Subtype.ext (le_antisymm
      (reflects_subset e sameMap.le) (reflects_subset e sameMap.ge)))
  have dis := sound _ (spec A).1 _ (spec B).1 sameColor differentKeys
  rw [(spec A).2,(spec B).2] at dis
  obtain ⟨v,hv⟩ := meet
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hv
  exact Finset.disjoint_left.mp dis (Finset.mem_map.mpr ⟨v,ha,rfl⟩)
    (Finset.mem_map.mpr ⟨v,hb,rfl⟩)

end E19Certificate

/-! Soundness of the concrete low-bit mask and color tables used for the Fin 13 leaf. -/
namespace E19MaskTable
open E19Certificate

def largeOK (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  largeMasks.all fun m => (table.map Prod.fst).contains m

def pairsOK (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  (List.range 13).all fun i => (List.range i).all fun j =>
    let edge := 2 ^ i + 2 ^ j
    largeMasks.any (fun m => (m &&& edge) == edge) || (table.map Prod.fst).contains edge

def validOK (limit : ℕ) (table : List (ℕ × ℕ)) : Bool :=
  table.all fun a => decide (a.2 < limit) && table.all fun b =>
    a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0

def tableOK (limit : ℕ) (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  largeOK largeMasks table && pairsOK largeMasks table && validOK limit table

def canon (largeMasks : List ℕ) : Family := (largeMasks.map decode).toFinset

private def entry (t : ℕ × ℕ) : ℕ × Fin 13 := (t.1,⟨t.2 % 13,Nat.mod_lt _ (by decide)⟩)

private theorem decode_and (m n : ℕ) : decode (m &&& n) = decode m ∩ decode n := by
  ext v
  simp [decode,Nat.testBit_and]

private theorem decode_pair (i j : Point) (ij : i < j) :
    decode (2^j.val + 2^i.val) = {i,j} := by
  have allPairs : ∀ a b : Fin 13, a < b → decode (2^b.val + 2^a.val) = {a,b} := by decide +kernel
  exact allPairs i j ij

theorem table_sound (limit : ℕ) (cap : limit ≤ 13) (masks : List ℕ) (table : List (ℕ × ℕ))
    (checked : tableOK limit masks table = true) (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun b => b.map e) = canon masks)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have good : largeOK masks table = true ∧ pairsOK masks table = true ∧
      validOK limit table = true := by
    simpa only [tableOK,Bool.and_eq_true,and_assoc] using checked
  let rows := (table.map entry).toFinset
  have lookup (m : ℕ) (hm : m ∈ table.map Prod.fst) : ∃ t ∈ rows, decode t.1 = decode m := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact ⟨entry t,List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩),rfl⟩
  have fact (a : ℕ × ℕ) (ha : a ∈ table) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good.2.2 a ha)
  apply color_of_table e form minimum linear rows
  · apply cover_completion
    · intro b hb
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact lookup _ (List.contains_iff_mem.mp (List.all_eq_true.mp good.1 m hm))
    · intro i j ij free
      let edge := 2^j.val + 2^i.val
      have pair := List.all_eq_true.mp (List.all_eq_true.mp good.2.1 j.val
        (List.mem_range.mpr j.isLt)) i.val (List.mem_range.mpr ij)
      rcases Bool.or_eq_true_iff.mp pair with inside | used
      · obtain ⟨m,hm,hme⟩ := List.any_eq_true.mp inside
        have me : m &&& edge = edge := beq_iff_eq.mp hme
        have inclusion := decode_and m edge
        rw [me] at inclusion
        have largeLine : decode m ∈ canon masks :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
        apply False.elim (free (decode m) largeLine ?_)
        rw [←decode_pair i j ij]
        intro v hv
        exact (Finset.mem_inter.mp (inclusion ▸ hv)).1
      · obtain ⟨t,ht,eq⟩ := lookup edge (List.contains_iff_mem.mp used)
        exact ⟨t,ht,eq.trans (decode_pair i j ij)⟩
  · intro t ht u hu same different
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have lowA : a.2 < 13 := (of_decide_eq_true (fact a ha).1).trans_le cap
    have lowB : b.2 < 13 := (of_decide_eq_true (fact b hb).1).trans_le cap
    have rawEq := congrArg Fin.val same
    change a.2 % 13 = b.2 % 13 at rawEq
    rw [Nat.mod_eq_of_lt lowA,Nat.mod_eq_of_lt lowB] at rawEq
    have neq : a.1 ≠ b.1 := different
    have ok := List.all_eq_true.mp (fact a ha).2 b hb
    have zero : a.1 &&& b.1 = 0 := by
      simpa [neq,rawEq] using ok
    have dis := decode_and a.1 b.1
    rw [zero] at dis
    have empty : decode 0 = ∅ := by ext v; simp [decode]
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    have mem : v ∈ decode a.1 ∩ decode b.1 := Finset.mem_inter.mpr ⟨hva,hvb⟩
    rw [←dis,empty] at mem
    exact Finset.notMem_empty v mem

end E19MaskTable

/-! From a compact checked coloring to the exact conclusion of the registered Fin 13 leaf. -/
namespace E19Packed
open E19Certificate

theorem coloring_of_packed (limit : ℕ) (cap : limit ≤ 13) (row : List ℕ × ℕ)
    (ok : good limit row = true) (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun a => a.map e) = E19MaskTable.canon row.1)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  E19MaskTable.table_sound limit cap row.1 (unpack (keys row.1) row.2) ok e form minimum linear

theorem six_seven_model_coloring (row : List ℕ × ℕ) (mem : row ∈ sixSeven)
    (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun a => a.map e) = E19MaskTable.canon row.1)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  coloring_of_packed 12 (by decide) row (List.all_eq_true.mp sixSeven_checked row mem)
    e form minimum linear

end E19Packed

namespace E19MappedFamily
open E19Certificate E19Unordered

def decoded (rows : List Nat) : Family := (rows.map decode).toFinset

/-- Unordered equivalence of integer incidence tables gives the literal
Finset-image equality consumed by the coloring certificate. The thirteenth
point is fixed as required for support twelve. -/
theorem transport {left right : List Nat} (equivalent : Equivalent 12 left right) :
    ∃ e : Point ≃ Point, e 12 = 12 ∧
      (decoded left).image (fun b => b.map e.toEmbedding) = decoded right := by
  obtain ⟨f,g,gf,fg,fix,forward,backward⟩ := equivalent
  have gfix (v : Nat) (hv : 12 ≤ v) : g v = v := by
    exact (congrArg g (fix v hv)).symm.trans (gf v)
  have fb (v : Point) : f v.val < 13 := by
    apply Nat.lt_of_not_ge
    intro high
    have eq := (gf v.val).symm.trans (gfix _ (by omega : 12 ≤ f v.val))
    omega
  have gb (v : Point) : g v.val < 13 := by
    apply Nat.lt_of_not_ge
    intro high
    have eq := (fg v.val).symm.trans (fix _ (by omega : 12 ≤ g v.val))
    omega
  let e : Point ≃ Point := {
    toFun := fun v => ⟨f v.val,fb v⟩
    invFun := fun v => ⟨g v.val,gb v⟩
    left_inv := fun v => Fin.ext (gf v.val)
    right_inv := fun v => Fin.ext (fg v.val) }
  have image_eq {m n : Nat} (agree : sameIncidence f m n) :
      (decode m).map e.toEmbedding = decode n := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    have bit : m.testBit x.val = n.testBit (e x).val := agree x.val
    constructor
    · intro belongs
      obtain ⟨z,hz,same⟩ := Finset.mem_map.mp belongs
      have zx : z = x := e.injective same
      subst z
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit.symm.trans (Finset.mem_filter.mp hz).2⟩
    · intro belongs
      exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,bit.trans (Finset.mem_filter.mp belongs).2⟩,rfl⟩
  have mem (rows : List Nat) (a : Block) :
      a ∈ decoded rows ↔ ∃ m ∈ rows, decode m = a := by
    simp only [decoded,List.mem_toFinset,List.mem_map]
  refine ⟨e,Fin.ext (fix 12 (Nat.le_refl 12)),?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨m,hm,rfl⟩ := (mem left a).mp ha
    obtain ⟨n,hn,agree⟩ := forward m hm
    exact (mem right _).mpr ⟨n,hn,(image_eq agree).symm⟩
  · intro ht
    obtain ⟨n,hn,rfl⟩ := (mem right t).mp ht
    obtain ⟨m,hm,agree⟩ := backward n hn
    exact Finset.mem_image.mpr ⟨decode m,(mem left _).mpr ⟨m,hm,rfl⟩,image_eq agree⟩

/-- A checked row colors every family whose large masks are equivalent to
that row under the actual unordered census normalization. -/
theorem color_represented {L : Family} (source : List Nat) (row : List Nat × Nat)
    (asMasks : large L = decoded source) (covered : Equivalent 12 source row.1)
    (k : Nat) (limit : k ≤ 13) (checked : E19Packed.good k row = true)
    (minimum : ∀ b ∈ L, 2 ≤ b.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨e,_,form⟩ := transport covered
  exact E19Packed.coloring_of_packed k limit row checked e.toEmbedding
    (by rw [asMasks]; exact form) minimum linear

end E19MappedFamily

namespace E19PhysicalPalette
open E19Certificate E19MappedFamily E19PaletteTransport

private theorem models_block {L : Family} {source : List Nat}
    (asMasks : large L = decoded source) {b : Block} (hb : b ∈ large L) :
    ∃ m ∈ source, decode m = b := by
  rw [asMasks] at hb
  simpa only [decoded,List.mem_toFinset,List.mem_map] using hb

/-- A proper coloring of the row masks supplies a proper coloring of the actual
large Finsets, even if the input list repeats a mask. -/
theorem five_on_blocks {L : Family} {source : List Nat} (asMasks : large L = decoded source)
    (five : Colorable 5 source) :
    ∃ c : (large L) → Fin 5, ∀ A B : (large L), A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨c,proper⟩ := five
  let mask (a : large L) := Classical.choose (models_block asMasks a.property)
  have spec (a : large L) : mask a ∈ source ∧ decode (mask a) = a.val :=
    Classical.choose_spec (models_block asMasks a.property)
  refine ⟨fun a => c (mask a),?_⟩
  intro a b distinct meet
  apply proper (mask a) (spec a).1 (mask b) (spec b).1
  · intro eq
    apply distinct
    apply Subtype.ext
    exact (spec a).2.symm.trans ((congrArg decode eq).trans (spec b).2)
  · obtain ⟨v,hv⟩ := meet
    have both := Finset.mem_inter.mp hv
    have ha : v ∈ decode (mask a) := (spec a).2.symm ▸ both.1
    have hb : v ∈ decode (mask b) := (spec b).2.symm ▸ both.2
    have xa : (mask a).testBit v.val = true := (Finset.mem_filter.mp ha).2
    have xb : (mask b).testBit v.val = true := (Finset.mem_filter.mp hb).2
    intro disjoint
    have no : (0 : Nat).testBit v.val ≠ true := by simp
    apply no
    calc
      (0 : Nat).testBit v.val = (mask a &&& mask b).testBit v.val :=
        congrArg (fun n : Nat => n.testBit v.val) disjoint.symm
      _ = true := by simp only [Nat.testBit_and,xa,xb]

/-- A missing encoded site and the fixed hole give two distinct absent points. -/
theorem support_le_eleven {L : Family} {source : List Nat}
    (asMasks : large L = decoded source) (bounded : ∀ m ∈ source, m < 2^12)
    (small : Missing 12 source) : ((large L).biUnion id).card ≤ 11 := by
  classical
  obtain ⟨i,hi,unused⟩ := small
  let v : Point := ⟨i,by omega⟩
  have different : v ≠ (12 : Point) := by
    intro eq
    have h := congrArg Fin.val eq
    change i = 12 at h
    omega
  have never (n : Point) (hn : ∀ m ∈ source, m.testBit n.val = false)
      (a : Block) (ha : a ∈ large L) : n ∉ a := by
    obtain ⟨m,hm,rfl⟩ := models_block asMasks ha
    intro mem
    have bit : m.testBit n.val = true := (Finset.mem_filter.mp mem).2
    rw [hn m hm] at bit
    contradiction
  have missV := never v unused
  have hole : ∀ a ∈ large L, (12 : Point) ∉ a := by
    apply never
    intro m hm
    exact Nat.testBit_lt_two_pow (bounded m hm)
  have subset : (large L).biUnion id ⊆ ((Finset.univ : Finset Point).erase 12).erase v := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
    · intro eq
      subst x
      exact missV a ha hx
    · intro eq
      subst x
      exact hole a ha hx
  calc
    ((large L).biUnion id).card ≤ (((Finset.univ : Finset Point).erase 12).erase v).card :=
      Finset.card_le_card subset
    _ = 11 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ (12 : Point))] <;> decide

/-- The actual thirteen-color conclusion for a twelve-site family whose large
blocks cannot receive five colors. The remaining census input is a representative
in the specified checked catalog. -/
theorem color_critical_of_classified {L : Family} {source : List Nat}
    (asMasks : large L = decoded source) (bounded : ∀ m ∈ source, m < 2^12)
    (support : ((large L).biUnion id).card = 12)
    (critical : ¬ ∃ c : (large L) → Fin 5, ∀ A B : (large L), A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (minimum : ∀ b ∈ L, 2 ≤ b.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (classified : Classified source) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  rcases classified with small | five | ⟨target,code,equiv,ok⟩
  · have cap := support_le_eleven asMasks bounded small
    omega
  · exact False.elim (critical (five_on_blocks asMasks five))
  · exact color_represented source (target,code) asMasks equiv 13 (by decide) ok minimum linear

theorem color_critical_from_catalog {L : Family} {source : List Nat} {catalog : List (List Nat)}
    (asMasks : large L = decoded source) (bounded : ∀ m ∈ source, m < 2^12)
    (support : ((large L).biUnion id).card = 12)
    (critical : ¬ ∃ c : (large L) → Fin 5, ∀ A B : (large L), A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (minimum : ∀ b ∈ L, 2 ≤ b.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (verified : E19PaletteJoin.CoveredList catalog)
    (represented : ∃ model ∈ catalog, E19Unordered.Equivalent 12 source model) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  color_critical_of_classified asMasks bounded support critical minimum linear
    (classify_from_catalog verified represented)

end E19PhysicalPalette

/-! The pair budget for a finite linear space, and consequences for the Fin 13 census. -/
namespace E19PairBudget
open Finset
open scoped BigOperators

theorem total_pairs {n : ℕ} (L : Finset (Finset (Fin n)))
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin n, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    ∑ b ∈ L, b.card.choose 2 = n.choose 2 := by
  classical
  have disjoint : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun b => b.powersetCard 2) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro p pa pb
    obtain ⟨sa,two⟩ := Finset.mem_powersetCard.mp pa
    obtain ⟨sb,_⟩ := Finset.mem_powersetCard.mp pb
    have sub : p ⊆ a ∩ b := fun v hv => Finset.mem_inter.mpr ⟨sa hv,sb hv⟩
    have le := Finset.card_le_card sub
    have bound := linear a ha b hb ne
    omega
  have allPairs : L.biUnion (fun b => b.powersetCard 2) = (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨b,_,inB⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp inB).2⟩
    · intro hp
      have two := (Finset.mem_powersetCard.mp hp).2
      obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp two
      obtain ⟨b,hb,hi,hj⟩ := cover i j ne
      apply Finset.mem_biUnion.mpr
      exact ⟨b,hb,Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩,two⟩⟩
  have count := congrArg Finset.card allPairs
  simpa only [Finset.card_biUnion disjoint,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using count

def cost (b : Finset (Fin 13)) := b.card.choose 2 - 1

theorem savings (L : Finset (Finset (Fin 13)))
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin 13, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b) + L.card = 78 := by
  classical
  have removeDoubles : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b = ∑ b ∈ L, cost b := by
    apply Finset.sum_filter_of_ne
    intro b hb nonzero
    have lower := minimum b hb
    by_contra! small
    have two : b.card = 2 := by omega
    exact nonzero (by simp [cost,two])
  have term (b : Finset (Fin 13)) (hb : b ∈ L) : cost b + 1 = b.card.choose 2 := by
    have pos := Nat.choose_pos (minimum b hb)
    unfold cost
    omega
  calc
    _ = (∑ b ∈ L, cost b) + ∑ _b ∈ L, 1 := by simp [removeDoubles]
    _ = ∑ b ∈ L, (cost b + 1) := Finset.sum_add_distrib.symm
    _ = ∑ b ∈ L, b.card.choose 2 := Finset.sum_congr rfl term
    _ = 78 := (total_pairs L linear cover).trans (by decide)

theorem budget_23 (L : Finset (Finset (Fin 13)))
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin 13, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (size : 55 ≤ L.card) : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b ≤ 23 := by
  have exactTotal := savings L minimum linear cover
  omega

theorem six_size_sum (S : Finset (Finset (Fin 13)))
    (small : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5)
    (six : S.card = 6) (budget : ∑ b ∈ S, cost b ≤ 23) :
    ∑ b ∈ S, b.card ≤ 21 := by
  have each {r : ℕ} (lo : 3 ≤ r) (hi : r ≤ 5) : 3*r ≤ r.choose 2 - 1 + 7 := by
    interval_cases r <;> decide
  have linearBound : 3 * (∑ b ∈ S, b.card) ≤ (∑ b ∈ S, cost b) + 42 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ b ∈ S, (cost b + 7) :=
        Finset.sum_le_sum fun b hb => each (small b hb).1 (small b hb).2
      _ = _ := by simp [Finset.sum_add_distrib,six]
  omega

/-- An exact accounting of the departure from the all-triple cost. -/
theorem profile (S : Finset (Finset (Fin 13)))
    (sizes : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) :
    ∑ b ∈ S, cost b = 2*S.card + 3*(S.filter (fun b => b.card=4)).card +
      7*(S.filter (fun b => b.card=5)).card := by
  classical
  have per {r : ℕ} (lo : 3 ≤ r) (hi : r ≤ 5) :
      r.choose 2 - 1 = 2 + (if r=4 then 3 else 0) + (if r=5 then 7 else 0) := by
    interval_cases r <;> decide
  have sumTest (r v : ℕ) :
      (∑ b ∈ S, if b.card=r then v else 0) = v*(S.filter (fun b => b.card=r)).card := by
    rw [←Finset.sum_filter]
    simp [Nat.mul_comm]
  calc
    _ = ∑ b ∈ S, (2 + (if b.card=4 then 3 else 0) + (if b.card=5 then 7 else 0)) :=
      Finset.sum_congr rfl (fun b hb => per (sizes b hb).1 (sizes b hb).2)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sumTest,sumTest]; simp [Nat.mul_comm]

theorem eleven_all_triples (S : Finset (Finset (Fin 13)))
    (sizes : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) (count : S.card = 11)
    (budget : ∑ b ∈ S, cost b ≤ 23) : ∀ b ∈ S, b.card = 3 := by
  classical
  have eq := profile S sizes
  rw [count] at eq
  intro b hb
  have interval := sizes b hb
  by_cases four : b.card = 4
  · have positive : 0 < (S.filter (fun u => u.card=4)).card :=
      Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,four⟩⟩
    omega
  by_cases five : b.card = 5
  · have positive : 0 < (S.filter (fun u => u.card=5)).card :=
      Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,five⟩⟩
    omega
  omega

end E19PairBudget

namespace E19PhysicalCensus
open E19Certificate E19MappedFamily E19MaskKey E19AutomaticExtension E19LayerWitness
open scoped BigOperators

/-- The first twelve incidence bits of a physical block in the chart with hole 12. -/
def encode (a : Block) : Nat :=
  key 0 (List.ofFn fun i : Fin 12 => if i.castSucc ∈ a then 1 else 0)

theorem encode_bound (a : Block) : encode a < 2^12 := by
  simpa [encode] using E19Transpose.key_bound 0
    (List.ofFn fun i : Fin 12 => if i.castSucc ∈ a then 1 else 0)

theorem read_bit (a : Block) (i : Fin 12) :
    (encode a).testBit i.val = decide (i.castSucc ∈ a) := by
  let ds := List.ofFn fun j : Fin 12 => if j.castSucc ∈ a then (1 : Nat) else 0
  have hi : i.val < ds.length := by simpa [ds] using i.isLt
  change (key 0 ds).testBit i.val = _
  rw [bit_key]
  simp only [entry,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
  simp only [ds,List.getElem_ofFn]
  change (if (⟨i.val,i.isLt⟩ : Fin 12).castSucc ∈ a then (1 : Nat) else 0).testBit 0 =
    decide (i.castSucc ∈ a)
  by_cases h : i.castSucc ∈ a <;> simp [h] <;> decide

theorem decode_encode (a : Block) (hole : (12 : Point) ∉ a) : decode (encode a) = a := by
  ext v
  simp only [decode,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases low : v.val < 12
  · let i : Fin 12 := ⟨v.val,low⟩
    have same : i.castSucc = v := Fin.ext rfl
    have val := read_bit a i
    change (encode a).testBit v.val = decide (i.castSucc ∈ a) at val
    rw [val,same,decide_eq_true_eq]
  · have same : v = (12 : Point) := by
      apply Fin.ext
      have bound := v.isLt
      change v.val = 12
      omega
    subst v
    have bit : (encode a).testBit 12 = false := Nat.testBit_lt_two_pow (encode_bound a)
    change (encode a).testBit 12 = true ↔ (12 : Point) ∈ a
    simp [bit,hole]

private theorem decoded_member {m : Nat} {rows : List Nat} (h : m ∈ rows) :
    decode m ∈ decoded rows := List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,h,rfl⟩)

theorem points_card {m : Nat} (bound : m < 2^12) : (points m).length = (decode m).card := by
  classical
  have same : (decode m).image Fin.val = (points m).toFinset := by
    ext n
    constructor
    · intro hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
      exact List.mem_toFinset.mpr ((point_spec bound).mpr (Finset.mem_filter.mp hv).2)
    · intro hn
      have member := List.mem_toFinset.mp hn
      have low : n < 12 := List.mem_range.mp (List.mem_filter.mp member).1
      let v : Point := ⟨n,by omega⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(point_spec bound).mp member⟩,rfl⟩
  have count := congrArg Finset.card same
  have nd : (points m).Nodup := List.nodup_range.sublist List.filter_sublist
  rw [Finset.card_image_of_injective _ Fin.val_injective,List.toFinset_card_of_nodup nd] at count
  exact count.symm

theorem decode_injective_bounded {m n : Nat} (bm : m < 2^12) (bn : n < 2^12)
    (same : decode m = decode n) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases low : x < 12
  · let v : Point := ⟨x,by omega⟩
    have h : v ∈ decode m ↔ v ∈ decode n := by rw [same]
    apply Bool.eq_iff_iff.mpr
    simpa only [decode,Finset.mem_filter,Finset.mem_univ,true_and,v] using h
  · have high := Nat.le_of_not_gt low
    have bd : 2^12 ≤ 2^x := Nat.pow_le_pow_right Nat.zero_lt_two high
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bm bd)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bn bd)).symm

/-- Finset induction produces a duplicate-free list of masks and preserves the
sum of pair losses exactly, independently of the order of construction. -/
theorem present (S : Family) (hole : ∀ a ∈ S, (12 : Point) ∉ a) :
    ∃ rows, decoded rows = S ∧ rows.Nodup ∧ (∀ m ∈ rows, m < 2^12) ∧
      loss rows = ∑ a ∈ S, E19PairBudget.cost a := by
  classical
  revert hole
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨[],by simp [decoded],by simp,by simp,by simp [loss]⟩
  | @insert a S fresh ih =>
    intro hole
    have clear : (12 : Point) ∉ a := hole a (Finset.mem_insert_self _ _)
    obtain ⟨rows,rep,nd,bounded,spent⟩ := ih
      (fun b hb => hole b (Finset.mem_insert_of_mem hb))
    let m := encode a
    have bitBound : m < 2^12 := encode_bound a
    have row : decode m = a := decode_encode a clear
    have absent : m ∉ rows := by
      intro hm
      have mem := decoded_member hm
      rw [rep,row] at mem
      exact fresh mem
    refine ⟨m::rows,?_,List.nodup_cons.mpr ⟨absent,nd⟩,?_,?_⟩
    · calc
        decoded (m::rows) = insert (decode m) (decoded rows) := by simp [decoded]
        _ = insert a S := by rw [row,rep]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | old
      · exact bitBound
      · exact bounded _ old
    · rw [Finset.sum_insert fresh]
      change (points m).length * ((points m).length - 1) / 2 - 1 + loss rows =
        E19PairBudget.cost a + _
      rw [points_card bitBound,row,spent,E19PairBudget.cost,Nat.choose_two_right]

/-- The physical incidence and counting hypotheses imply all fields of the
unordered census geometry. -/
theorem geometry (L : Family) (hole : ∀ a ∈ large L, (12 : Point) ∉ a)
    (upper : ∀ a ∈ large L, a.card ≤ 5)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (many : 55 ≤ L.card) :
    ∃ rows, large L = decoded rows ∧ E19CensusOrder.Geometry rows := by
  obtain ⟨rows,rep,nd,bd,spent⟩ := present (large L) hole
  have member (m) (hm : m ∈ rows) : decode m ∈ large L := rep ▸ decoded_member hm
  refine ⟨rows,rep.symm,nd,bd,?_,?_,?_⟩
  · intro m hm
    have low : 3 ≤ (decode m).card := (Finset.mem_filter.mp (member m hm)).2
    have high := upper _ (member m hm)
    change 3 ≤ (points m).length ∧ (points m).length < 6
    rw [points_card (bd m hm)]
    omega
  · intro m hm n hn diff x y mx my nx ny
    have physical : decode m ≠ decode n := fun e => diff (decode_injective_bounded (bd m hm) (bd n hn) e)
    have cap := linear _ (Finset.mem_filter.mp (member m hm)).1 _
      (Finset.mem_filter.mp (member n hn)).1 physical
    have low {i : Nat} (h : m.testBit i = true) : i < 12 :=
      List.mem_range.mp (List.mem_filter.mp ((point_spec (bd m hm)).mpr h)).1
    let vx : Point := ⟨x,by have h := low mx; omega⟩
    let vy : Point := ⟨y,by have h := low my; omega⟩
    have both (v : Point) (mh : m.testBit v.val = true) (nh : n.testBit v.val = true) :
        v ∈ decode m ∩ decode n := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,mh⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nh⟩⟩
    exact congrArg Fin.val (Finset.card_le_one.mp cap vx (both vx mx nx) vy (both vy my ny))
  · rw [spent]
    exact E19PairBudget.budget_23 L minimum linear pairs many

/-- In the fixed-hole chart only the finite geometric coverage and finite
palette coverage remain; the input contains no numerical encoding hypotheses. -/
theorem color_of_classified_geometry (L : Family) (hole : ∀ a ∈ large L, (12 : Point) ∉ a)
    (upper : ∀ a ∈ large L, a.card ≤ 5) (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (many : 55 ≤ L.card) (support : ((large L).biUnion id).card = 12)
    (critical : ¬ ∃ c : (large L) → Fin 5, ∀ A B : (large L), A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (classify : ∀ rows, E19CensusOrder.Geometry rows → E19PaletteTransport.Classified rows) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨rows,rep,geo⟩ := geometry L hole upper minimum linear pairs many
  exact E19PhysicalPalette.color_critical_of_classified rep geo.bounded support critical
    minimum linear (classify rows geo)

theorem color_from_census (L : Family) (hole : ∀ a ∈ large L, (12 : Point) ∉ a)
    (upper : ∀ a ∈ large L, a.card ≤ 5) (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (many : 55 ≤ L.card) (support : ((large L).biUnion id).card = 12)
    (critical : ¬ ∃ c : (large L) → Fin 5, ∀ A B : (large L), A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B)
    (catalog : Nat → List (List Nat))
    (geometries : ∀ rows, E19CensusOrder.Geometry rows →
      ∃ model ∈ catalog rows.length, E19Unordered.Equivalent 12 rows model)
    (palettes : ∀ k ≤ 11, E19PaletteJoin.CoveredList (catalog k)) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨rows,rep,geo⟩ := geometry L hole upper minimum linear pairs many
  obtain ⟨ordered,p,legal⟩ := E19CensusOrder.arrange geo
  have short : rows.length ≤ 11 := by
    rw [p.length_eq]
    exact E19CensusBound.length_le_eleven legal
  exact E19PhysicalPalette.color_critical_from_catalog rep geo.bounded support critical minimum linear
    (palettes rows.length short) (geometries rows geo)

end E19PhysicalCensus

namespace E19NineParent
open E19Certificate E19MappedFamily E19AutomaticExtension E19LayerWitness E19CensusInduction
open scoped BigOperators

private theorem counts {rows : List Nat} (nd : rows.Nodup)
    (bd : ∀ m∈rows, m<2^12) :
    (decoded rows).card=rows.length ∧
      (∑ A∈decoded rows,A.card.choose 2-1)=loss rows := by
  induction rows with
  | nil => simp [decoded,loss]
  | cons m rows ih =>
    have n := List.nodup_cons.mp nd
    have bm := bd m List.mem_cons_self
    have tail (x : Nat) (hx : x∈rows) := bd x (List.mem_cons_of_mem _ hx)
    have old := ih n.2 tail
    have absent : decode m∉decoded rows := by
      intro mem
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      exact n.1 ((E19PhysicalCensus.decode_injective_bounded (tail x hx) bm eq) ▸ hx)
    have ins : decoded (m::rows)=insert (decode m) (decoded rows) := by simp [decoded]
    rw [ins,Finset.card_insert_of_notMem absent,Finset.sum_insert absent,old.1,old.2]
    constructor
    · rfl
    · change (decode m).card.choose 2-1+loss rows=
        (points m).length*((points m).length-1)/2-1+loss rows
      rw [E19PhysicalCensus.points_card bm,Nat.choose_two_right]

private theorem decoded_mem {rows : List Nat} {m : Nat} (h : m∈rows) :
    decode m∈decoded rows := List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,h,rfl⟩)

private theorem large {rows : List Nat} (geo : E19CensusOrder.Geometry rows) :
    ∀ A∈decoded rows, 3≤A.card := by
  intro A ha
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  rw [←E19PhysicalCensus.points_card (geo.bounded m hm)]
  exact (geo.size m hm).1

private theorem pairwise {rows : List Nat} (geo : E19CensusOrder.Geometry rows) :
    ∀ A∈decoded rows, ∀ B∈decoded rows, A≠B → (A∩B).card≤1 := by
  intro A ha B hb ne
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have a:=Finset.mem_inter.mp hx
  have b:=Finset.mem_inter.mp hy
  exact Fin.ext (geo.linear m hm n hn (fun h => ne (congrArg decode h)) x.val y.val
    (Finset.mem_filter.mp a.1).2 (Finset.mem_filter.mp b.1).2
    (Finset.mem_filter.mp a.2).2 (Finset.mem_filter.mp b.2).2)

private theorem decoded_apart {m n : Nat} (bm : m<2^12)
    (dis : Disjoint (decode m) (decode n)) : m &&& n=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hm : m.testBit i=true
  · have low : i<12 := List.mem_range.mp (List.mem_filter.mp ((point_spec bm).mpr hm)).1
    let x : Point := ⟨i,by omega⟩
    have a : x∈decode m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
    have no : n.testBit i≠true := fun hn => Finset.disjoint_left.mp dis a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    cases hn : n.testBit i <;> simp_all [Nat.testBit_and]
  · cases e : m.testBit i <;> simp_all [Nat.testBit_and]

private theorem in_sites {rows : List Nat} (geo : E19CensusOrder.Geometry rows) (A : Block)
    (ha : A∈decoded rows) : A⊆Finset.univ.erase (12 : Point) := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  intro x hx
  refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
  intro same
  subst x
  have bad : m.testBit 12=true := (Finset.mem_filter.mp hx).2
  rw [Nat.testBit_lt_two_pow (geo.bounded m hm)] at bad
  contradiction

/-- Any legal geometry of ranks nine through eleven contains two disjoint
cardinality-three masks, in the original site coordinates. -/
theorem disjoint_masks {rows : List Nat} (geo : E19CensusOrder.Geometry rows) (nine : 9≤rows.length) :
    ∃ m∈rows, ∃ n∈rows, E19CensusOrder.card m=3 ∧ E19CensusOrder.card n=3 ∧ m≠n ∧ m &&& n=0 := by
  classical
  let S:=Finset.univ.erase (12 : Point)
  have sites : S.card≤12 := by decide
  have data:=counts geo.distinct geo.bounded
  obtain ⟨A,ha,B,hb,sa,sb,ne,dis⟩ := E19DisjointTriples.disjoint_within_budget sites (in_sites geo)
    (large geo) (pairwise geo) (data.2.trans_le geo.budget) (by omega : 9≤(decoded rows).card)
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  exact ⟨m,hm,n,hn,(E19PhysicalCensus.points_card (geo.bounded m hm)).trans sa,
    (E19PhysicalCensus.points_card (geo.bounded n hn)).trans sb,
    fun eq => ne (congrArg decode eq),decoded_apart (geo.bounded m hm) dis⟩

private theorem constant_sorted {rows : List Nat} (all : ∀ m∈rows, E19CensusOrder.card m=3) :
    rows.Pairwise (fun m n => E19CensusOrder.card n≤E19CensusOrder.card m) := by
  induction rows with
  | nil => exact .nil
  | cons m rows ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun n hn => by rw [all m List.mem_cons_self,all n (List.mem_cons_of_mem _ hn)],
      ih (fun n hn => all n (List.mem_cons_of_mem _ hn))⟩

private theorem legal_tail {m : Nat} {rows : List Nat} (h : Legal (m::rows)) : Legal rows := by
  cases h <;> assumption

/-- A ten- or eleven-line instance is a legal continuation of a nine-line
instance by one block or by two disjoint blocks. The original labels, complete
legality, and missing-site/five-color continuation hypotheses are preserved. -/
theorem decompose {rows : List Nat} (geo : E19CensusOrder.Geometry rows)
    (rank : rows.length=10 ∨ rows.length=11) :
    ∃ future old : List Nat, rows.Perm (future++old) ∧ old.length=9 ∧ Legal old ∧
      Legal (future++old) ∧ (future++old).Nodup ∧
      (∀ m∈future, ∀ n∈future, m≠n → m &&& n=0) := by
  classical
  rcases rank with ten|eleven
  · obtain ⟨ordered,p,leg⟩ := E19CensusOrder.arrange geo
    cases ordered with
    | nil => have size:=p.length_eq; simp at size; omega
    | cons m old =>
      have size:=p.length_eq
      refine ⟨[m],old,p,?_,legal_tail leg,leg,p.nodup geo.distinct,?_⟩
      · simp only [List.length_cons] at size;omega
      · intro a ha b hb ne
        simp only [List.mem_singleton] at ha hb
        exact False.elim (ne (ha.trans hb.symm))
  · have data:=counts geo.distinct geo.bounded
    have allBlock:=E19DisjointTriples.all_triples_of_eleven (large geo) (data.2.trans_le geo.budget)
      (data.1.trans eleven)
    have all (m : Nat) (hm : m∈rows) : E19CensusOrder.card m=3 :=
      (E19PhysicalCensus.points_card (geo.bounded m hm)).trans (allBlock _ (decoded_mem hm))
    obtain ⟨m,hm,n,hn,_,_,ne,apart⟩ := disjoint_masks geo (by omega)
    let mid:=rows.erase m
    let old:=mid.erase n
    have hn' : n∈mid := (List.mem_erase_of_ne ne.symm).mpr hn
    have p : rows.Perm (m::n::old) :=
      (List.perm_cons_erase hm).trans ((List.perm_cons_erase hn').cons m)
    have leg : Legal (m::n::old) := E19CensusOrder.ordered_legal (geo.perm p)
      (constant_sorted (fun j hj => all j (p.mem_iff.mpr hj)))
    have size:=p.length_eq
    refine ⟨[m,n],old,p,?_,legal_tail (legal_tail leg),leg,p.nodup geo.distinct,?_⟩
    · simp only [List.length_cons] at size;omega
    · intro a ha b hb diff
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact False.elim (diff rfl)
      · exact apart
      · simpa only [Nat.and_comm] using apart
      · exact False.elim (diff rfl)

private theorem some_disjoint_masks {rows : List Nat} (geo : E19CensusOrder.Geometry rows)
    (eight : 8≤rows.length) : ∃ m∈rows, ∃ n∈rows, m≠n ∧ m &&& n=0 := by
  let S:=Finset.univ.erase (12 : Point)
  have sites : S.card≤12 := by decide
  have data:=counts geo.distinct geo.bounded
  obtain ⟨A,ha,B,hb,ne,dis⟩ := E19DisjointTriples.disjoint_at_eight sites (in_sites geo)
    (large geo) (pairwise geo) (data.2.trans_le geo.budget) (by omega : 8≤(decoded rows).card)
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  exact ⟨m,hm,n,hn,fun eq => ne (congrArg decode eq),decoded_apart (geo.bounded m hm) dis⟩

private theorem geo_tail {m : Nat} {rows : List Nat} (geo : E19CensusOrder.Geometry (m::rows)) :
    E19CensusOrder.Geometry rows := by
  refine ⟨(List.nodup_cons.mp geo.distinct).2,fun n h => geo.bounded n (.tail _ h),
    fun n h => geo.size n (.tail _ h),fun n h r j => geo.linear n (.tail _ h) r (.tail _ j),?_⟩
  have h:=geo.budget
  change (points m).length*((points m).length-1)/2-1+loss rows≤23 at h
  omega

/-- With unconditional twelve-color parents, ranks seven and eight only need
the six-line bank. The six-line parent can be arranged in legal order after the
matching is removed. -/
theorem decompose_six {rows : List Nat} (geo : E19CensusOrder.Geometry rows)
    (rank : rows.length=7 ∨ rows.length=8) :
    ∃ future old : List Nat, rows.Perm (future++old) ∧ old.length=6 ∧ Legal old ∧
      old.Nodup ∧ (∀ m∈future, ∀ n∈future, m≠n → m &&& n=0) := by
  classical
  rcases rank with seven|eight
  · obtain ⟨ordered,p,leg⟩ := E19CensusOrder.arrange geo
    cases ordered with
    | nil => have size:=p.length_eq; simp at size; omega
    | cons m old =>
      have size:=p.length_eq
      refine ⟨[m],old,p,?_,legal_tail leg,(List.nodup_cons.mp (p.nodup geo.distinct)).2,?_⟩
      · simp only [List.length_cons] at size;omega
      · intro a ha b hb ne
        simp only [List.mem_singleton] at ha hb
        exact False.elim (ne (ha.trans hb.symm))
  · obtain ⟨m,hm,n,hn,ne,apart⟩ := some_disjoint_masks geo eight.ge
    let mid:=rows.erase m
    let rest:=mid.erase n
    have hn' : n∈mid := (List.mem_erase_of_ne ne.symm).mpr hn
    have take : rows.Perm (m::n::rest) :=
      (List.perm_cons_erase hm).trans ((List.perm_cons_erase hn').cons m)
    have remain:=geo_tail (geo_tail (geo.perm take))
    obtain ⟨old,reorder,leg⟩:=E19CensusOrder.arrange remain
    have perm:=take.trans ((reorder.cons n).cons m)
    have size:=perm.length_eq
    refine ⟨[m,n],old,perm,?_,leg,reorder.nodup remain.distinct,?_⟩
    · simp only [List.length_cons] at size;omega
    · intro a ha b hb diff
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact False.elim (diff rfl)
      · exact apart
      · simpa only [Nat.and_comm] using apart
      · exact False.elim (diff rfl)

end E19NineParent

namespace E19ArbitraryHole
open E19Certificate

def Proper (k : Nat) (L : Family) : Prop :=
  ∃ c : L → Fin k, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def relabel (e : Point ≃ Point) (L : Family) : Family := L.map e.finsetCongr.toEmbedding

private theorem placed (e : Point ≃ Point) {L : Family} {a : Block} (ha : a ∈ L) :
    e.finsetCongr a ∈ relabel e L := Finset.mem_map.mpr ⟨a,ha,rfl⟩

theorem large_relabel (e : Point ≃ Point) (L : Family) : large (relabel e L) = relabel e (large L) := by
  ext b
  constructor
  · intro hb
    obtain ⟨h,low⟩ := Finset.mem_filter.mp hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
    have size : 3 ≤ a.card := by simpa using low
    exact placed e (Finset.mem_filter.mpr ⟨ha,size⟩)
  · intro hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨ha,size⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨placed e ha,by simpa using size⟩

theorem support_relabel (e : Point ≃ Point) (F : Family) :
    (relabel e F).biUnion id = (F.biUnion id).map e.toEmbedding := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨u,hu,eq⟩ := Finset.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨u,Finset.mem_biUnion.mpr ⟨a,ha,hu⟩,eq⟩
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨a,ha,mem⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨e.finsetCongr a,placed e ha,Finset.mem_map.mpr ⟨u,mem,rfl⟩⟩

theorem pull_coloring {k : Nat} (e : Point ≃ Point) {L : Family}
    (colored : Proper k (relabel e L)) : Proper k L := by
  obtain ⟨c,proper⟩ := colored
  let send (a : L) : relabel e L := ⟨e.finsetCongr a.val,placed e a.property⟩
  refine ⟨fun a => c (send a),?_⟩
  intro a b ne meet
  apply proper (send a) (send b)
  · intro eq
    exact ne (Subtype.ext (e.finsetCongr.injective (congrArg Subtype.val eq)))
  · obtain ⟨v,hv⟩ := meet
    obtain ⟨va,vb⟩ := Finset.mem_inter.mp hv
    exact ⟨e v,Finset.mem_inter.mpr
      ⟨Finset.mem_map.mpr ⟨v,va,rfl⟩,Finset.mem_map.mpr ⟨v,vb,rfl⟩⟩⟩

/-- Choose the missing site in the original thirteen-point family, move it
to point 12, apply the census, and pull the resulting coloring back. -/
theorem color_of_named_hole (k : Nat) (L : Family)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (upper : ∀ a ∈ L, a.card ≤ 5) (many : 55 ≤ L.card)
    (support : ((large L).biUnion id).card = 12) (critical : ¬ Proper 5 (large L))
    (atHole : ∀ P : Family, (∀ a ∈ large P, (12 : Point) ∉ a) →
      (∀ a ∈ large P, a.card ≤ 5) → (∀ a ∈ P, 2 ≤ a.card) →
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a ∩ b).card ≤ 1) →
      (∀ i j : Point, i ≠ j → ∃ b ∈ P, i ∈ b ∧ j ∈ b) → 55 ≤ P.card →
      ((large P).biUnion id).card = 12 → (¬ Proper 5 (large P)) → Proper k P) : Proper k L := by
  classical
  have fewer : ((large L).biUnion id).card < (Finset.univ : Finset Point).card := by
    rw [support,Finset.card_univ,Fintype.card_fin] <;> decide
  obtain ⟨hole,_,absent⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
  let e : Point ≃ Point := Equiv.swap hole 12
  have sends : e hole = (12 : Point) := Equiv.swap_apply_left _ _
  have clear (a : Block) (ha : a ∈ large (relabel e L)) : (12 : Point) ∉ a := by
    intro member
    have covered : (12 : Point) ∈ (large (relabel e L)).biUnion id :=
      Finset.mem_biUnion.mpr ⟨a,ha,member⟩
    rw [large_relabel,support_relabel] at covered
    obtain ⟨v,hv,v12⟩ := Finset.mem_map.mp covered
    have eq : v = hole := e.injective (v12.trans sends.symm)
    exact absent (eq ▸ hv)
  have upper' (b : Block) (hb : b ∈ large (relabel e L)) : b.card ≤ 5 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hb).1
    simpa using upper a ha
  have minimum' (b : Block) (hb : b ∈ relabel e L) : 2 ≤ b.card := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    simpa using minimum a ha
  have linear' (a : Block) (ha : a ∈ relabel e L) (b : Block) (hb : b ∈ relabel e L)
      (diff : a ≠ b) : (a ∩ b).card ≤ 1 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    have ne : x ≠ y := fun eq => diff (congrArg e.finsetCongr eq)
    change (x.map e.toEmbedding ∩ y.map e.toEmbedding).card ≤ 1
    rw [← Finset.map_inter,Finset.card_map]
    exact linear x hx y hy ne
  have pairs' (i j : Point) (ne : i ≠ j) : ∃ b ∈ relabel e L, i ∈ b ∧ j ∈ b := by
    have distinct : e.symm i ≠ e.symm j := fun h => ne (e.symm.injective h)
    obtain ⟨a,ha,hi,hj⟩ := pairs _ _ distinct
    exact ⟨e.finsetCongr a,placed e ha,Finset.mem_map.mpr ⟨e.symm i,hi,e.apply_symm_apply i⟩,
      Finset.mem_map.mpr ⟨e.symm j,hj,e.apply_symm_apply j⟩⟩
  have many' : 55 ≤ (relabel e L).card := by simpa [relabel] using many
  have support' : ((large (relabel e L)).biUnion id).card = 12 := by
    rw [large_relabel,support_relabel,Finset.card_map,support]
  have critical' : ¬ Proper 5 (large (relabel e L)) := by
    rw [large_relabel]
    exact fun h => critical (pull_coloring e h)
  exact pull_coloring e (atHole (relabel e L) clear upper' minimum' linear' pairs' many' support' critical')

theorem color_of_classified_geometry (L : Family)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (upper : ∀ a ∈ L, a.card ≤ 5) (many : 55 ≤ L.card)
    (support : ((large L).biUnion id).card = 12) (critical : ¬ Proper 5 (large L))
    (classify : ∀ rows, E19CensusOrder.Geometry rows → E19PaletteTransport.Classified rows) : Proper 13 L := by
  apply color_of_named_hole 13 L minimum linear pairs upper many support critical
  intro P clear upperP minimumP linearP pairsP manyP supportP criticalP
  exact E19PhysicalCensus.color_of_classified_geometry P clear upperP minimumP linearP
    pairsP manyP supportP criticalP classify

theorem color_from_census (L : Family)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (pairs : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (upper : ∀ a ∈ L, a.card ≤ 5) (many : 55 ≤ L.card)
    (support : ((large L).biUnion id).card = 12) (critical : ¬ Proper 5 (large L))
    (catalog : Nat → List (List Nat))
    (geometries : ∀ rows, E19CensusOrder.Geometry rows →
      ∃ model ∈ catalog rows.length, E19Unordered.Equivalent 12 rows model)
    (palettes : ∀ k ≤ 11, E19PaletteJoin.CoveredList (catalog k)) : Proper 13 L := by
  apply color_of_classified_geometry L minimum linear pairs upper many support critical
  intro rows geo
  obtain ⟨ordered,p,legal⟩ := E19CensusOrder.arrange geo
  have short : rows.length ≤ 11 := by
    rw [p.length_eq]
    exact E19CensusBound.length_le_eleven legal
  exact E19PaletteTransport.classify_from_catalog (palettes rows.length short) (geometries rows geo)

end E19ArbitraryHole

namespace E19RegisteredPalette

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v : Fin 13,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B : Finset (Fin 13),
          B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The exact registered H3 follows from the finite structural and palette
catalog checks on the twelve usable sites. -/
theorem exact_H3 (catalog : Nat → List (List Nat))
    (geometries : ∀ rows, E19CensusOrder.Geometry rows →
      ∃ model ∈ catalog rows.length, E19Unordered.Equivalent 12 rows model)
    (palettes : ∀ k ≤ 11, E19PaletteJoin.CoveredList (catalog k)) : H3 := by
  intro L minimum linear pairs _ many _ _ upper critical support
  exact E19ArbitraryHole.color_from_census L minimum linear pairs upper many support critical
    catalog geometries palettes

/-- A pruned census can return the classification of the input rows directly. -/
theorem classified_H3
    (classify : ∀ rows, E19CensusOrder.Geometry rows → E19PaletteTransport.Classified rows) : H3 := by
  intro L minimum linear pairs _ many _ _ upper critical support
  exact E19ArbitraryHole.color_of_classified_geometry L minimum linear pairs upper many support critical classify

end E19RegisteredPalette

namespace E19FreshMatching

abbrev Family (α : Type*) := Finset (Finset α)

def Proper {α : Type*} [DecidableEq α] (k : Nat) (L : Family α) : Prop :=
  ∃ c : L → Fin k, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Any family of pairwise disjoint new blocks uses one fresh color.
Extra blocks in the old family may be discarded. -/
theorem extend {α : Type*} [DecidableEq α] {k : Nat} {old L : Family α}
    (painted : Proper k old)
    (matching : ∀ A ∈ L, A ∉ old → ∀ B ∈ L, B ∉ old → A ≠ B → ¬ (A ∩ B).Nonempty) :
    Proper (k+1) L := by
  classical
  obtain ⟨paint,proper⟩ := painted
  let color (A : L) : Fin (k+1) :=
    if h : A.val ∈ old then (paint ⟨A.val,h⟩).castSucc else Fin.last k
  have spare (x : Fin k) : x.castSucc ≠ Fin.last k :=
    fun h => (Nat.ne_of_lt x.isLt) (congrArg Fin.val h)
  refine ⟨color,?_⟩
  intro A B diff overlap same
  by_cases ha : A.val ∈ old
  · by_cases hb : B.val ∈ old
    · simp only [color,dif_pos ha,dif_pos hb] at same
      have ne : (⟨A.val,ha⟩ : old) ≠ ⟨B.val,hb⟩ :=
        fun h => diff (Subtype.ext (congrArg Subtype.val h))
      exact proper _ _ ne overlap (Fin.ext (congrArg Fin.val same))
    · simp only [color,dif_pos ha,dif_neg hb] at same
      exact spare _ same
  · by_cases hb : B.val ∈ old
    · simp only [color,dif_neg ha,dif_pos hb] at same
      exact spare _ same.symm
    · exact matching A.val A.property ha B.val B.property hb
        (fun h => diff (Subtype.ext h)) overlap

/-- It suffices to color the original blocks outside a matching. -/
theorem restore {α : Type*} [DecidableEq α] {k : Nat} (L removed : Family α)
    (painted : Proper k (L \ removed))
    (matching : ∀ A ∈ removed, ∀ B ∈ removed, A ≠ B → ¬ (A ∩ B).Nonempty) :
    Proper (k+1) L := by
  apply extend painted
  intro A ha oldA B hb oldB ne meet
  have inA : A ∈ removed := by
    by_contra absent
    exact oldA (Finset.mem_sdiff.mpr ⟨ha,absent⟩)
  have inB : B ∈ removed := by
    by_contra absent
    exact oldB (Finset.mem_sdiff.mpr ⟨hb,absent⟩)
  exact matching A inA B inB ne meet

end E19FreshMatching

namespace E19ExactPaletteTable
open E19Certificate E19MaskTable

private def entry {k : ℕ} (positive : 0 < k) (t : ℕ × ℕ) : ℕ × Fin k :=
  (t.1,⟨t.2 % k,Nat.mod_lt _ positive⟩)

private theorem decode_and (m n : ℕ) : decode (m &&& n) = decode m ∩ decode n := by
  ext v
  simp [decode,Nat.testBit_and]

private theorem decode_pair (i j : Point) (ij : i < j) :
    decode (2^j.val + 2^i.val) = {i,j} := by
  have allPairs : ∀ a b : Fin 13, a < b → decode (2^b.val + 2^a.val) = {a,b} := by decide +kernel
  exact allPairs i j ij

theorem table_sound (limit : ℕ) (positive : 0 < limit) (masks : List ℕ) (table : List (ℕ × ℕ))
    (checked : tableOK limit masks table = true) (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun b => b.map e) = canon masks)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin limit, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have good : largeOK masks table = true ∧ pairsOK masks table = true ∧
      validOK limit table = true := by
    simpa only [tableOK,Bool.and_eq_true,and_assoc] using checked
  let rows := (table.map (entry positive)).toFinset
  have lookup (m : ℕ) (hm : m ∈ table.map Prod.fst) : ∃ t ∈ rows, decode t.1 = decode m := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact ⟨entry positive t,List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩),rfl⟩
  have fact (a : ℕ × ℕ) (ha : a ∈ table) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good.2.2 a ha)
  apply color_of_table e form minimum linear rows
  · apply cover_completion
    · intro b hb
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact lookup _ (List.contains_iff_mem.mp (List.all_eq_true.mp good.1 m hm))
    · intro i j ij free
      let edge := 2^j.val + 2^i.val
      have pair := List.all_eq_true.mp (List.all_eq_true.mp good.2.1 j.val
        (List.mem_range.mpr j.isLt)) i.val (List.mem_range.mpr ij)
      rcases Bool.or_eq_true_iff.mp pair with inside | used
      · obtain ⟨m,hm,hme⟩ := List.any_eq_true.mp inside
        have me : m &&& edge = edge := beq_iff_eq.mp hme
        have inclusion := decode_and m edge
        rw [me] at inclusion
        have largeLine : decode m ∈ canon masks :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
        apply False.elim (free (decode m) largeLine ?_)
        rw [←decode_pair i j ij]
        intro v hv
        exact (Finset.mem_inter.mp (inclusion ▸ hv)).1
      · obtain ⟨t,ht,eq⟩ := lookup edge (List.contains_iff_mem.mp used)
        exact ⟨t,ht,eq.trans (decode_pair i j ij)⟩
  · intro t ht u hu same different
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have lowA : a.2 < limit := of_decide_eq_true (fact a ha).1
    have lowB : b.2 < limit := of_decide_eq_true (fact b hb).1
    have rawEq := congrArg Fin.val same
    change a.2 % limit = b.2 % limit at rawEq
    rw [Nat.mod_eq_of_lt lowA,Nat.mod_eq_of_lt lowB] at rawEq
    have neq : a.1 ≠ b.1 := different
    have ok := List.all_eq_true.mp (fact a ha).2 b hb
    have zero : a.1 &&& b.1 = 0 := by
      simpa [neq,rawEq] using ok
    have dis := decode_and a.1 b.1
    rw [zero] at dis
    have empty : decode 0 = ∅ := by ext v; simp [decode]
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    have mem : v ∈ decode a.1 ∩ decode b.1 := Finset.mem_inter.mpr ⟨hva,hvb⟩
    rw [←dis,empty] at mem
    exact Finset.notMem_empty v mem


/-- The codomain is the actual bound certified by the packed color table. -/
theorem color_of_packed {k : ℕ} (positive : 0 < k) (row : List Nat × Nat)
    (checked : E19Packed.good k row = true) (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun b => b.map e) = canon row.1)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin k, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  table_sound k positive row.1 (E19Packed.unpack (E19Packed.keys row.1) row.2) checked
    e form minimum linear

end E19ExactPaletteTable

namespace E19PhysicalMatchingExtension
open E19Certificate E19MappedFamily

theorem decoded_append (left right : List Nat) :
    decoded (left ++ right) = decoded left ∪ decoded right := by
  ext A
  simp [decoded]

theorem mask_separation {m n : Nat} (apart : m &&& n = 0) :
    ¬ (decode m ∩ decode n).Nonempty := by
  rintro ⟨x,hx⟩
  have hm : m.testBit x.val = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
  have hn : n.testBit x.val = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have h := congrArg (fun z : Nat => z.testBit x.val) apart
  simp [Nat.testBit_and,hm,hn] at h

/-- A model for the remaining large blocks supplies twelve colors to every old
physical block. A matching of omitted large blocks takes the thirteenth. -/
theorem from_twelve {L : Family} {future old model : List Nat} {code : Nat}
    (represented : large L = decoded (future ++ old))
    (minimum : ∀ A ∈ L, 2 ≤ A.card)
    (linear : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (matching : ∀ m ∈ future, ∀ n ∈ future, m ≠ n → m &&& n = 0)
    (equiv : E19Unordered.Equivalent 12 old model)
    (checked : E19Packed.good 12 (model,code) = true) :
    E19FreshMatching.Proper 13 L := by
  classical
  let prior := L.filter fun A => A.card < 3 ∨ A ∈ decoded old
  have sub (A : Block) (ha : A ∈ prior) : A ∈ L := (Finset.mem_filter.mp ha).1
  have oldInL (A : Block) (ha : A ∈ decoded old) : A ∈ large L := by
    rw [represented,decoded_append]
    exact Finset.mem_union_right _ ha
  have masks : large prior = decoded old := by
    ext A
    constructor
    · intro ha
      obtain ⟨hp,big⟩ := Finset.mem_filter.mp ha
      rcases (Finset.mem_filter.mp hp).2 with small | present
      · exact False.elim ((Nat.not_lt_of_ge big) small)
      · exact present
    · intro ha
      obtain ⟨hL,big⟩ := Finset.mem_filter.mp (oldInL A ha)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hL,Or.inr ha⟩,big⟩
  obtain ⟨e,_,form⟩ := transport equiv
  have priorColored : E19FreshMatching.Proper 12 prior :=
    E19ExactPaletteTable.color_of_packed (by decide) (model,code) checked e.toEmbedding
      (by rw [masks]; exact form) (fun A ha => minimum A (sub A ha))
      (fun A ha B hb => linear A (sub A ha) B (sub B hb))
  have omitted (A : Block) (ha : A ∈ L) (outside : A ∉ prior) : A ∈ decoded future := by
    have largeA : 3 ≤ A.card := by
      apply Nat.le_of_not_gt
      intro small
      exact outside (Finset.mem_filter.mpr ⟨ha,Or.inl small⟩)
    have belongs : A ∈ large L := Finset.mem_filter.mpr ⟨ha,largeA⟩
    rw [represented,decoded_append] at belongs
    rcases Finset.mem_union.mp belongs with fresh | existing
    · exact fresh
    · exact False.elim (outside (Finset.mem_filter.mpr ⟨ha,Or.inr existing⟩))
  apply E19FreshMatching.extend priorColored
  intro A ha absentA B hb absentB diff
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (omitted A ha absentA))
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (omitted B hb absentB))
  exact mask_separation (matching m hm n hn (fun h => diff (congrArg decode h)))

end E19PhysicalMatchingExtension

namespace E19RegisteredFresh
open E19Certificate E19MappedFamily

def Restorable (rows : List Nat) : Prop :=
  E19PaletteTransport.Classified rows ∨
  ∃ future old model code, rows.Perm (future ++ old) ∧
    (∀ m ∈ future, ∀ n ∈ future, m ≠ n → m &&& n = 0) ∧
    E19Unordered.Equivalent 12 old model ∧ E19Packed.good 12 (model,code) = true

theorem five {rows future old : List Nat} (perm : rows.Perm (future ++ old))
    (paint : E19PaletteTransport.Colorable 5 (future ++ old)) : Restorable rows :=
  Or.inl (Or.inr (Or.inl (E19PaletteTransport.coloring_of_equivalent
    (E19PaletteTransport.equivalent_of_perm (w := 12) perm) paint)))

theorem parent {rows future old model : List Nat} {code : Nat}
    (perm : rows.Perm (future ++ old))
    (matching : ∀ m ∈ future, ∀ n ∈ future, m ≠ n → m &&& n = 0)
    (equiv : E19Unordered.Equivalent 12 old model)
    (ok : E19Packed.good 12 (model,code) = true) : Restorable rows :=
  Or.inr ⟨future,old,model,code,perm,matching,equiv,ok⟩

theorem decoded_perm {rows more : List Nat} (perm : rows.Perm more) : decoded rows = decoded more := by
  ext x
  exact (List.mem_toFinset.trans ((perm.map decode).mem_iff.trans List.mem_toFinset.symm))

/-- No geometry of rank above eleven needs a certificate, and all ranks
below six admit a direct five-color assignment. -/
theorem six_through_eleven
    (cert : ∀ rows, E19CensusOrder.Geometry rows → 6 ≤ rows.length → rows.length ≤ 11 →
      Restorable rows) (rows : List Nat) (geo : E19CensusOrder.Geometry rows) : Restorable rows := by
  by_cases short : rows.length ≤ 5
  · exact Or.inl (E19PalettePigeonhole.short_classified rows short)
  · obtain ⟨ordered,p,legal⟩ := E19CensusOrder.arrange geo
    have cap : rows.length ≤ 11 := by
      rw [p.length_eq]
      exact E19CensusBound.length_le_eleven legal
    exact cert rows geo (by omega) cap

/-- The exact registered finite-space conclusion accepts ordinary palette
classifications or a twelve-color certificate underneath a matching. -/
theorem exact_H3 (finish : ∀ rows, E19CensusOrder.Geometry rows → Restorable rows) :
    E19RegisteredPalette.H3 := by
  intro L minimum linear pairs _ many _ _ upper critical support
  apply E19ArbitraryHole.color_of_named_hole 13 L minimum linear pairs upper many support critical
  intro P clear upperP minP linP pairsP manyP supportP criticalP
  obtain ⟨rows,rep,geo⟩ := E19PhysicalCensus.geometry P clear upperP minP linP pairsP manyP
  rcases finish rows geo with classified | ⟨future,old,model,code,perm,matchRows,equiv,check⟩
  · exact E19PhysicalPalette.color_critical_of_classified rep geo.bounded supportP criticalP
      minP linP classified
  · exact E19PhysicalMatchingExtension.from_twelve (rep.trans (decoded_perm perm))
      minP linP matchRows equiv check

end E19RegisteredFresh

namespace E19TrimmedH3
open E19RestrictedCensus E19ProceduralCensus E19CensusInduction E19CensusAdvance
open E19RegisteredFresh E19PaletteTransport E19CensusOrder E19Unordered
open E19TwoPassGreedy

def multiplier (i : Nat) : Nat :=
  match i % 4 with
  | 0 => 1
  | 1 => 7
  | 2 => 5
  | _ => 11

def priorities : List (List Nat) :=
  ((List.range 48).map fun i => (List.range 12).map fun c => (multiplier i*c+i/4)%12) ++
  [[10,1,7,5,6,8,9,3,2,0,11,4]]

def palette (rows : Family) (priority : List Nat) : Bool :=
  let sorted := ordered rows
  let full := E19Packed.keys sorted
  let initialSlots := (full.take (full.length - 12)).map initial
  match fill priority initialSlots.length initialSlots with
  | none => false
  | some slots => E19Packed.Fast.quick 12 (sorted,word slots)

def colorful (rows : Family) : Bool := priorities.any (palette rows)

def Certified (rows : Family) : Prop :=
  ∃ model code, Equivalent 12 rows model ∧ E19Packed.good 12 (model,code) = true

theorem certified_palette {rows : Family} (ok : colorful rows = true) : Certified rows := by
  obtain ⟨order,_,checked⟩ := List.any_eq_true.mp ok
  let full := E19Packed.keys (ordered rows)
  let slots := (full.take (full.length - 12)).map initial
  change (match fill order slots.length slots with
    | none => false
    | some answer => E19Packed.Fast.quick 12 (ordered rows,word answer)) = true at checked
  cases chosen : fill order slots.length slots with
  | none => simp only [chosen] at checked
  | some answer =>
    have h : E19Packed.Fast.quick 12 (ordered rows,word answer) = true := by
      simpa only [chosen] using checked
    exact ⟨_,_,equivalent_of_perm (List.mergeSort_perm rows _).symm,
      E19Packed.Fast.quick_sound 12 _ h⟩

def passed (rule : Nat → Bool) (k : Nat) : Bool :=
  ((List.range k).all fun j => (models rule j).all regular) &&
    (models rule k).all colorful

theorem certify {rule : Nat → Bool} {k : Nat} (ok : passed rule k = true)
    (rows : Family) (legal : Legal rows) (nd : rows.Nodup) (size : rows.length = k)
    (shape : eligible rule rows) : Certified rows := by
  obtain ⟨levels,colors⟩ := Bool.and_eq_true_iff.mp ok
  have reg : ∀ j < k, ∀ p ∈ models rule j, regular p = true := by
    intro j hj p hp
    exact List.all_eq_true.mp (List.all_eq_true.mp levels j (List.mem_range.mpr hj)) p hp
  obtain ⟨p,hp,edge⟩ := E19RestrictedCensus.original reg rows legal nd size shape
  obtain ⟨model,code,eq,good⟩ := certified_palette (List.all_eq_true.mp colors p hp)
  exact ⟨_,_,E19Unordered.trans edge eq,good⟩

def verified : Bool := passed anySize 6 && (passed onlyThree 8 && passed onlyThree 9)

private theorem tailLegal {m : Nat} {rows : Family} (legal : Legal (m::rows)) : Legal rows := by
  cases legal with | extend h _ _ _ _ _ => exact h

private theorem suffixND {xs ys : Family} (nd : (xs ++ ys).Nodup) : ys.Nodup := by
  induction xs with
  | nil => exact nd
  | cons x xs ih => exact ih (List.nodup_cons.mp nd).2

private theorem one_match (m : Nat) :
    ∀ a ∈ [m], ∀ b ∈ [m], a ≠ b → a &&& b = 0 := by
  intro a ha b hb ne
  simp only [List.mem_singleton] at ha hb
  exact False.elim (ne (ha.trans hb.symm))

private theorem six {old : Family} (ok : passed anySize 6 = true) (legal : Legal old)
    (nd : old.Nodup) (size : old.length = 6) : Certified old := by
  exact certify ok old legal nd size (fun _ _ => rfl)

private theorem first {rows : Family} (ok : passed anySize 6 = true) (geo : Geometry rows)
    (rank : rows.length = 6) : Restorable rows := by
  obtain ⟨old,perm,legal⟩ := arrange geo
  obtain ⟨target,code,iso,checked⟩ := six ok legal (perm.nodup geo.distinct)
    (perm.length_eq.symm.trans rank)
  apply E19RegisteredFresh.parent (future := []) (old := old) (model := target) perm _ iso checked
  simp

private theorem middle {rows : Family} (ok : passed anySize 6 = true) (geo : Geometry rows)
    (rank : rows.length = 7 ∨ rows.length = 8) : Restorable rows := by
  obtain ⟨future,old,perm,sixRows,legal,nd,matching⟩ := E19NineParent.decompose_six geo rank
  obtain ⟨_,_,iso,good⟩ := six ok legal nd sixRows
  exact E19RegisteredFresh.parent perm matching iso good

private theorem ninth {rows : Family} (ok : passed onlyThree 8 = true) (geo : Geometry rows)
    (rank : rows.length = 9) : Restorable rows := by
  obtain ⟨orderedRows,perm,legal⟩ := arrange geo
  cases orderedRows with
  | nil => have e := perm.length_eq; simp at e; omega
  | cons m old =>
    have size := perm.length_eq
    have oldSize : old.length = 8 := by simp only [List.length_cons] at size; omega
    have trip := E19TripleParents.tail legal (by rw [←perm.length_eq,rank])
    obtain ⟨_,_,iso,good⟩ := certify ok old (tailLegal legal)
      (List.nodup_cons.mp (perm.nodup geo.distinct)).2 oldSize (triple_eligible trip)
    exact E19RegisteredFresh.parent (future := [m]) perm (one_match m) iso good

private theorem last {rows : Family} (ok : passed onlyThree 9 = true) (geo : Geometry rows)
    (rank : rows.length = 10 ∨ rows.length = 11) : Restorable rows := by
  obtain ⟨future,old,perm,nine,prior,full,nd,matching⟩ := E19NineParent.decompose geo rank
  cases future with
  | nil => have e := perm.length_eq; simp only [List.nil_append] at e; omega
  | cons head more =>
    have n : 9 ≤ ((head::more) ++ old).length := by
      rw [←perm.length_eq]
      omega
    have triples := E19TripleParents.tail full n
    have oldTrip : E19TripleParents.Triples old := by
      intro m hm
      exact triples m (List.mem_append_right _ hm)
    obtain ⟨_,_,iso,good⟩ := certify ok old prior (suffixND nd) nine (triple_eligible oldTrip)
    exact E19RegisteredFresh.parent perm matching iso good

theorem restorable (ok : verified = true) : ∀ rows, Geometry rows → Restorable rows := by
  obtain ⟨sixOK,later⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨eightOK,nineOK⟩ := Bool.and_eq_true_iff.mp later
  apply E19RegisteredFresh.six_through_eleven
  intro rows geo lo hi
  by_cases s : rows.length = 6
  · exact first sixOK geo s
  by_cases m : rows.length = 7 ∨ rows.length = 8
  · exact middle sixOK geo m
  by_cases n : rows.length = 9
  · exact ninth eightOK geo n
  exact last nineOK geo (by omega)

end E19TrimmedH3

namespace E19TrimmedComplete

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem finite : E19TrimmedH3.verified = true := by decide +kernel

theorem restores : ∀ rows, E19CensusOrder.Geometry rows → E19RegisteredFresh.Restorable rows :=
  E19TrimmedH3.restorable finite

theorem registered : E19RegisteredPalette.H3 := E19RegisteredFresh.exact_H3 restores

end E19TrimmedComplete

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  exact E19RegisteredFresh.exact_H3 E19TrimmedComplete.restores
