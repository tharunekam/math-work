import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib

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

namespace E19PartialChild
open E19Certificate E19MappedFamily E19PhysicalCensus E19ArbitraryHole E19MaskKey
open E19AutomaticExtension E19LayerWitness
open scoped BigOperators

theorem decoded_card (rows : List Nat) (nd : rows.Nodup) (bounded : ∀ m ∈ rows, m < 2^12) :
    (decoded rows).card = rows.length := by
  induction rows with
  | nil => simp [decoded]
  | cons m old ih =>
    have n := List.nodup_cons.mp nd
    have left := bounded m (List.mem_cons_self ..)
    have right (q : Nat) (hq : q ∈ old) := bounded q (List.mem_cons_of_mem _ hq)
    have absent : decode m ∉ decoded old := by
      intro h
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact n.1 ((decode_injective_bounded (right q hq) left eq) ▸ hq)
    have split : decoded (m :: old) = insert (decode m) (decoded old) := by simp [decoded]
    rw [split,Finset.card_insert_of_notMem absent,ih n.2 right,List.length_cons]

theorem geometry_of_budget (L : Family) (hole : ∀ a ∈ large L, (12 : Point) ∉ a)
    (upper : ∀ a ∈ large L, a.card ≤ 5)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (paid : (∑ a ∈ large L, E19PairBudget.cost a) ≤ 23) :
    ∃ rows, large L = decoded rows ∧ rows.length = (large L).card ∧ E19CensusOrder.Geometry rows := by
  obtain ⟨rows,rep,nd,bd,spent⟩ := present (large L) hole
  have member (m) (hm : m ∈ rows) : decode m ∈ large L := rep ▸ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩))
  refine ⟨rows,rep.symm,?_,?_⟩
  · rw [← rep,decoded_card rows nd bd]
  refine ⟨nd,bd,?_,?_,?_⟩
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
    exact paid

def RankComplete (k : Nat) : Prop := ∀ rows, E19CensusOrder.Geometry rows →
  rows.length = k → ∃ model code, E19Unordered.Equivalent 12 rows model ∧ E19Packed.good 12 (model,code) = true

theorem solve_partial {k : Nat} (done : RankComplete k) (L : Family) (S : Finset Point)
    (minimum : ∀ A ∈ L, 2 ≤ A.card)
    (linear : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) (upper : ∀ A ∈ L, A.card ≤ 5)
    (size : S.card ≤ 12) (inside : ∀ A ∈ large L, A ⊆ S)
    (paid : (∑ A ∈ large L, A.card.choose 2 - 1) ≤ 23) (rank : (large L).card = k) : Proper 12 L := by
  classical
  have fewer : S.card < (Finset.univ : Finset Point).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨hole,_,missing⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
  let e : Point ≃ Point := Equiv.swap hole 12
  have sends : e hole = (12 : Point) := Equiv.swap_apply_left _ _
  have clear (b : Block) (hb : b ∈ large (relabel e L)) : (12 : Point) ∉ b := by
    rw [large_relabel] at hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    intro h
    obtain ⟨v,hv,v12⟩ := Finset.mem_map.mp h
    have eq : v = hole := e.injective (v12.trans sends.symm)
    exact missing (eq ▸ inside a ha hv)
  have upper' (b : Block) (hb : b ∈ large (relabel e L)) : b.card ≤ 5 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hb).1
    simpa using upper a ha
  have min' (b : Block) (hb : b ∈ relabel e L) : 2 ≤ b.card := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    simpa using minimum a ha
  have lin' (a : Block) (ha : a ∈ relabel e L) (b : Block) (hb : b ∈ relabel e L)
      (ne : a ≠ b) : (a ∩ b).card ≤ 1 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    change (x.map e.toEmbedding ∩ y.map e.toEmbedding).card ≤ 1
    rw [← Finset.map_inter,Finset.card_map]
    exact linear x hx y hy (fun eq => ne (congrArg e.finsetCongr eq))
  have paid' : (∑ A ∈ large (relabel e L), E19PairBudget.cost A) ≤ 23 := by
    rw [large_relabel]
    simpa [relabel,E19PairBudget.cost] using paid
  have rank' : (large (relabel e L)).card = k := by
    rw [large_relabel]
    simpa [relabel] using rank
  obtain ⟨rows,rep,count,geo⟩ := geometry_of_budget (relabel e L) clear upper' lin' paid'
  obtain ⟨model,code,equiv,checked⟩ := done rows geo (count.trans rank')
  obtain ⟨f,_,form⟩ := transport equiv
  apply pull_coloring e
  exact E19ExactPaletteTable.color_of_packed (by decide) (model,code) checked f.toEmbedding
    (by rw [rep]; exact form) min' lin'

end E19PartialChild

namespace E19PrunedTail
open E19AutomaticExtension E19LayerWitness E19CensusAdvance E19CensusInduction
open E19CensusInvariants E19Unordered E19PaletteTransport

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

end E19PrunedTail

namespace E19ProceduralCensus
open E19LayerWitness E19Unordered E19PaletteTransport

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

end E19ProceduralCensus

namespace E19RowOrderHints
open E19ProceduralCensus E19CensusInduction E19CensusAdvance E19LayerWitness
open E19Unordered E19PaletteTransport E19PrunedTail

/-- Interpret the mixed-radix index of a permutation. Its mathematical
correctness is independently checked by the existing layer witness. -/
def unrank : Nat → Family → Nat → Family
  | 0,_,_ => []
  | fuel+1,pool,key =>
    let n := pool.length
    let x := (pool[key % n]?).getD 0
    x :: unrank fuel (pool.erase x) (key / n)

def children (parent : Family) (radix : Nat) : List Nat → Nat → Pool
  | [],_ => []
  | x :: xs,word =>
    let order := fun rows : Family => unrank rows.length rows (word % radix)
    child order parent x :: children parent radix xs (word / radix)

theorem includes_child (p : Family) (radix word : Nat) {xs : List Nat} {x : Nat}
    (h : x ∈ xs) : ∃ q ∈ children p radix xs word, Equivalent 12 (x :: p) q := by
  induction xs generalizing word with
  | nil => simp at h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | he
    · refine ⟨_,List.mem_cons_self ..,?_⟩
      apply child_equivalent
    · obtain ⟨q,hq,eq⟩ := ih (word / radix) he
      exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩

def choices (p : Family) : List Nat :=
  ((candidates p).mergeSort (fun a b => decide (a ≤ b))).eraseDups

private theorem keeps_choice {p : Family} {x : Nat} (mem : x ∈ candidates p) :
    x ∈ choices p := by
  unfold choices
  have sorted := (List.mergeSort_perm (candidates p) (fun a b => decide (a ≤ b))).mem_iff.mpr mem
  exact List.mem_eraseDups.mpr sorted

def emit (radix : Nat) : Pool → List Nat → Pool
  | [],_ => []
  | p :: rest,hints => children p radix (choices p) (hints.headD 0) ++ emit radix rest hints.tail

theorem covers_edge (radix : Nat) {parents : Pool} (hints : List Nat) {p : Family} {x : Nat}
    (hp : p ∈ parents) (candidate : x ∈ candidates p) :
    ∃ q ∈ emit radix parents hints, Equivalent 12 (x :: p) q := by
  induction parents generalizing hints with
  | nil => simp at hp
  | cons head tail ih =>
    rcases List.mem_cons.mp hp with rfl | rest
    · obtain ⟨q,hq,eq⟩ := includes_child _ radix (hints.headD 0) (keeps_choice candidate)
      exact ⟨q,List.mem_append_left _ hq,eq⟩
    · obtain ⟨q,hq,eq⟩ := ih hints.tail rest
      exact ⟨q,List.mem_append_right _ hq,eq⟩

def bank (radix : Nat → Nat) (hints : Nat → List Nat) : Nat → Pool
  | 0 => [[]]
  | n+1 => dedup (emit (radix n) (bank radix hints n) (hints n))

theorem represented (radix : Nat → Nat) (hints : Nat → List Nat) {k : Nat}
    (good : ∀ j < k, ∀ p ∈ bank radix hints j, regular p = true)
    (rows : Family) (legal : Legal rows) (distinct : rows.Nodup) (size : rows.length = k) :
    ∃ p ∈ bank radix hints k, Equivalent 12 rows p := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => exact ⟨[],by simp [bank],equivalent_of_perm (List.Perm.refl _)⟩
    | cons m old => simp at size
  | succ k ih =>
    cases rows with
    | nil => simp at size
    | cons m old =>
      have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      have oldND := (List.nodup_cons.mp distinct).2
      have shorter : old.length = k := by simpa only [List.length_cons,Nat.succ.injEq] using size
      obtain ⟨p,member,iso⟩ := ih (fun j hj => good j (Nat.lt_succ_of_lt hj)) old before oldND shorter
      obtain ⟨x,hx,matched⟩ := visit iso oldND legal (good k (Nat.lt_succ_self k) p member)
      obtain ⟨q,hq,eq⟩ := covers_edge (radix k) (hints k) member hx
      exact ⟨q,kept hq,E19Unordered.trans matched eq⟩

end E19RowOrderHints

namespace E19PhysicalPages
open E19ProceduralCensus E19Unordered E19PaletteTransport

def ordered (p : Family) := p.mergeSort (fun a b => decide (a ≤ b))

def HasTwelve (p : Family) : Prop :=
  ∃ model code, Equivalent 12 p model ∧ E19Packed.good 12 (model,code) = true

/-- Spokes always have the fixed labels 0 to 11, so only ordinary digits
occupy space in the certificate. -/
def checkPage : Pool → Nat → Bool
  | [],_ => true
  | p :: ps,word =>
    let model := ordered p
    let place := 16^((E19Packed.keys model).length-12)
    let code := word % place + 0xba9876543210 * place
    E19Packed.Fast.quick 12 (model,code) && checkPage ps (word/place)

theorem page_sound {xs : Pool} {word : Nat} (checked : checkPage xs word = true) :
    ∀ q ∈ xs, HasTwelve q := by
  induction xs generalizing word with
  | nil => simp
  | cons p ps ih =>
    have both := Bool.and_eq_true_iff.mp checked
    intro q hq
    rcases List.mem_cons.mp hq with rfl | old
    · exact ⟨ordered p,_,equivalent_of_perm (List.mergeSort_perm p _).symm,
        E19Packed.Fast.quick_sound _ _ both.1⟩
    · exact ih both.2 q old

def check : List Nat → Pool → Bool
  | [],xs => xs.isEmpty
  | word :: more,xs => checkPage (xs.take 16) word && check more (xs.drop 16)

theorem all_sound {words : List Nat} {xs : Pool} (pass : check words xs = true) :
    ∀ q ∈ xs, HasTwelve q := by
  induction words generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons p ps => simp [check] at pass
  | cons w ws ih =>
    have both := Bool.and_eq_true_iff.mp pass
    intro q hq
    have joined : q ∈ xs.take 16 ++ xs.drop 16 := by simpa using hq
    rcases List.mem_append.mp joined with first | later
    · exact page_sound both.1 q first
    · exact ih both.2 q later

end E19PhysicalPages

namespace E19RefinedRowHints
open E19ProceduralCensus E19LayerWitness E19Unordered E19PaletteTransport

private def get (xs : List Nat) (i : Nat) := (xs[i]?).getD 0

/-- Neighbor-label tokens end in a comma or at end of string; old color
tokens end in a colon. These differ at the decimal prefixes 1, 10, 11. -/
private def neighborDigit (a : Nat) :=
  if a < 2 then a else if a < 10 then a+2 else a-8

private def baseDigit (a : Nat) :=
  if a = 0 then 0 else if a < 10 then a+2 else a-9

private def profile (old : Nat) (neighbors : List Nat) : Nat :=
  let sorted := neighbors.mergeSort (fun a b => decide (a ≤ b))
  let digits := sorted.foldl (fun soFar k => 16*soFar + neighborDigit k + 1) (baseDigit old)
  digits * 16^(12 - neighbors.length)

private def rank (profiles : List Nat) : List Nat :=
  let values := (profiles.mergeSort (fun a b => decide (a ≤ b))).eraseDups
  profiles.map values.idxOf

private def colored (parts : List (List Nat)) (self neighbors : List Nat) : List Nat :=
  rank (List.zipWith (fun old part => profile old (part.map (get neighbors))) self parts)

private def refine (rowSites siteRows : List (List Nat)) : Nat → List Nat → List Nat → List Nat
  | 0,rowColors,_ => rowColors
  | fuel+1,rowColors,siteColors =>
    let nextRows := colored rowSites rowColors siteColors
    if fuel = 0 then nextRows else
      refine rowSites siteRows fuel nextRows (colored siteRows siteColors nextRows)

/-- First three incidence refinements. The grouping is only a compression
heuristic and carries no assumption into the equivalence proof. -/
def groups (rows : Family) : Pool :=
  let sites := List.range (width rows)
  let indices := List.range rows.length
  let rowSites := rows.map (fun m => sites.filter m.testBit)
  let siteRows := sites.map (fun v => indices.filter (fun i => (get rows i).testBit v))
  let classes := refine rowSites siteRows 3 (List.replicate rows.length 0) (List.replicate sites.length 0)
  let labels := (classes.mergeSort (fun a b => decide (a ≤ b))).eraseDups
  labels.map (fun c => (indices.filter (fun i => get classes i == c)).map (get rows))

private def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

/-- Successive tie groups consume only their actual factorial radix.
A singleton consumes no bits of the parent stream. -/
def read : Pool → Nat → Family × Nat
  | [],word => ([],word)
  | g :: gs,word =>
    let r := factorial g.length
    let rest := read gs (word/r)
    (E19RowOrderHints.unrank g.length g (word%r) ++ rest.1,rest.2)

def children (p : Family) : List Nat → Nat → Pool
  | [],_ => []
  | x :: xs,word =>
    let witness := read (groups (x :: p)) word
    child (fun _ => witness.1) p x :: children p xs witness.2

private theorem chosen {p : Family} {x : Nat} {xs : List Nat} (word : Nat) (hx : x ∈ xs) :
    ∃ q ∈ children p xs word, Equivalent 12 (x :: p) q := by
  induction xs generalizing word with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | tail
    · exact ⟨_,List.mem_cons_self ..,child_equivalent _ _ _⟩
    · obtain ⟨q,hq,eq⟩ := ih (read (groups (a :: p)) word).2 tail
      exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩

def emit (eligible : Family → List Nat) : Pool → List Nat → Pool
  | [],_ => []
  | p :: ps,words =>
    children p (eligible p) (words.headD 0) ++ emit eligible ps words.tail

def step (eligible : Family → List Nat) (parents : Pool) (words : List Nat) :=
  dedup (emit eligible parents words)

private theorem emitted (eligible : Family → List Nat) {parents : Pool} {p : Family} {x : Nat}
    (words : List Nat) (hp : p ∈ parents) (hx : x ∈ eligible p) :
    ∃ q ∈ emit eligible parents words, Equivalent 12 (x :: p) q := by
  induction parents generalizing words with
  | nil => simp at hp
  | cons first rest ih =>
    rcases List.mem_cons.mp hp with rfl | later
    · obtain ⟨q,hq,eq⟩ := chosen (words.headD 0) hx
      exact ⟨q,List.mem_append_left _ hq,eq⟩
    · obtain ⟨q,hq,eq⟩ := ih words.tail later
      exact ⟨q,List.mem_append_right _ hq,eq⟩

theorem covers (eligible : Family → List Nat) {parents : Pool} {p : Family} {x : Nat}
    (words : List Nat) (hp : p ∈ parents) (hx : x ∈ eligible p) :
    ∃ q ∈ step eligible parents words, Equivalent 12 (x :: p) q := by
  obtain ⟨q,hq,eq⟩ := emitted eligible words hp hx
  exact ⟨q,kept hq,eq⟩

end E19RefinedRowHints

namespace E19UnaryPalette
open E19ProceduralCensus E19PhysicalPages E19PaletteTransport

/-- The thirteen low mask bits for color c occupy the c-th packed field. -/
def usedMask (state color : Nat) : Nat := (state >>> (13*color)) &&& 8191

def initialUsed : Nat :=
  (List.range 12).foldl (fun state c => state ||| ((2^c) <<< (13*c))) 0

def choices (state mask : Nat) : List Nat :=
  (List.range 12).filter (fun c => (usedMask state c &&& mask) == 0)

/-- Ones skip choices. Selecting the final available color needs no
terminating bit, so a forced assignment consumes no tape. -/
def takeChoice : List Nat → Nat → Option (Nat × Nat)
  | [],_ => none
  | [c],bits => some (c,bits)
  | c :: d :: rest,bits =>
    if bits%2 = 0 then some (c,bits/2) else takeChoice (d :: rest) (bits/2)

def decode : List Nat → Nat → Nat → Option (Nat × Nat)
  | [],_,tape => some (0xba9876543210,tape)
  | m :: ms,state,tape => do
    let (c,bits) ← takeChoice (choices state m) tape
    let more := state ||| (m <<< (13*c))
    let (tail,remaining) ← decode ms more bits
    return (c+16*tail,remaining)

def physical (model : Family) (tape : Nat) : Option (Nat × Nat) :=
  let full := E19Packed.keys model
  decode (full.take (full.length-12)) initialUsed tape

def page : Pool → Nat → Bool
  | [],_ => true
  | p :: rest,tape =>
    let model := ordered p
    match physical model tape with
    | none => false
    | some (code,bits) => E19Packed.Fast.quick 12 (model,code) && page rest bits

theorem page_sound {xs : Pool} {tape : Nat} (checked : page xs tape = true) :
    ∀ p ∈ xs, HasTwelve p := by
  induction xs generalizing tape with
  | nil => simp
  | cons head tail ih =>
    cases decoded : physical (ordered head) tape with
    | none => simp [page,decoded] at checked
    | some parts =>
      obtain ⟨code,bits⟩ := parts
      have both : E19Packed.Fast.quick 12 (ordered head,code) = true ∧ page tail bits = true := by
        simpa only [page,decoded,Bool.and_eq_true] using checked
      intro p hp
      rcases List.mem_cons.mp hp with rfl | later
      · exact ⟨ordered head,code,equivalent_of_perm (List.mergeSort_perm head _).symm,
          E19Packed.Fast.quick_sound _ _ both.1⟩
      · exact ih both.2 p later

def check : List Nat → Pool → Bool
  | [],xs => xs.isEmpty
  | h :: hs,xs => page (xs.take 16) h && check hs (xs.drop 16)

theorem sound {tapes : List Nat} {xs : Pool} (pass : check tapes xs = true) :
    ∀ p ∈ xs, HasTwelve p := by
  induction tapes generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons head rest => simp [check] at pass
  | cons h rest ih =>
    have both := Bool.and_eq_true_iff.mp pass
    intro p hp
    have joined : p ∈ xs.take 16 ++ xs.drop 16 := by simpa using hp
    rcases List.mem_append.mp joined with first | later
    · exact page_sound both.1 p first
    · exact ih both.2 p later

end E19UnaryPalette

namespace E19V3HintData

set_option maxRecDepth 240000 in
def general1 : List Nat := [
  0x0]

set_option maxRecDepth 240000 in
def general2 : List Nat := [
  0x3,0x3,0x3]

set_option maxRecDepth 240000 in
def general3 : List Nat := [
  0x2ff,0x3,0x1,0x5f,0x0,0x47ff,0x0,0x7,0x7,0x8ff,0x7,0x0]

set_option maxRecDepth 240000 in
def general4 : List Nat := [
  0x50ffffff,0x7,0x0,0x1,0x0,0x6bffffff,0x7f,0x0,0x2f,0x0,0x0,0x7f,
  0x7,0x0,0x1,0x0,0x1ff,0x1,0x7f,0x0,0x26717fffffffffff,0x1,0x0,0x11ffffff,
  0x0,0xffff,0x0,0x99c5fffffff,0x0,0x7ff,0x1ff,0x0,0x0,0x47fff,0x3ff,0x3f,
  0x0,0x143ffff,0x3,0xbf,0x0,0x5ff,0x5ff,0x0,0x0,0x0,0x2f,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]

set_option maxRecDepth 240000 in
def general5 : List Nat := [
  0x797f,0xbfffffff,0x1,0x7ffff,0x0,0x0,0x0,0x1,0x0,0x567f5ffffffffffffffffffff,0x8ffffffffff,0x1ff,
  0xffff,0x4ce2fffffffff,0x1ff,0x0,0x0,0x5f,0xf,0x0,0x3,0x0,0x0,0x5,
  0x0,0x1,0x0,0x1,0x81bf0f87dd4ffe844fff81f,0x7,0x0,0x7,0x0,0x0,0xff,0x7,
  0x0,0x0,0xbff,0x1f,0x0,0x0,0x0,0x3,0x3fffff,0x0,0x19a0ffffffffffffffffffff,0x3f,
  0x0,0x3,0x50fffffff,0x1f,0x0,0x7fffffff,0x0,0x7fff,0x7,0x0,0x0,0x0,
  0x0,0x1,0x50fffffff,0x0,0x1fffff,0x0,0x2ffe7ffe7fe7fff,0x206fc0655bffffeee9ffffffff867ffffffffffffff,0xffff,0xffffff,0x0,0x23ffff,
  0x0,0x0,0x81bf0ffffffffffffffff,0xffff,0x0,0x0,0xf,0x0,0x3ff,0x0,0x1fffffffffff,0x1dfffffffffffffff,
  0x3ff,0x7ff,0x3,0x0,0x0,0x0,0x1,0x0,0x0,0x0,0x3f,0x0,
  0x0,0x3ffdfff7ff,0xfff,0xfffffff,0x7,0x0,0x0,0x2b3fafffffffffffff,0x3f,0x0,0x6bf,0x0,
  0x1f,0x0,0x1,0xa1ffffffffff,0x1fffffff,0xff,0xf,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x1fffff,0x0,0x0,0x3f,0x0,0x0,0x0,0x0,0x1,0x8b7ffb7ffffff,
  0x3f,0x7,0x0,0x0,0x5ffffff,0xffffff,0xd7fffffffffffff,0x1,0x1f,0x0,0x23fffffffffff,0x287ffffff,
  0x0,0x0,0x3,0x0,0x7ff7ff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x3ff,0x1ffff,0x1ed2fd76a977fffffffffffffffff,0xfff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5ffffff,
  0x0,0x1fff,0x0,0x0,0x0,0x17f,0x0,0x0,0x0,0x5ffff,0x50ffff,0x0,
  0x0,0x0,0x0,0x0,0x110f9f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x3,0x0,0x0,0x0,0xff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0xf,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5,
  0x0,0x0,0x0,0x0,0x1,0x0,0x0]

set_option maxRecDepth 240000 in
def general6 : List Nat := [
  0x7ff,0x0,0x1ff,0x0,0x1115ffffff,0x3ff,0x0,0x17ffcfffc3f5f5787,0x0,0x0,0x0,0x0,
  0xb7,0x0,0x50fffffffffff,0x0,0xf,0x1,0x3ff,0x47f0,0x23ff,0x0,0x0,0x0,
  0x0,0x0,0x0,0x44179e8821dff54df9aeb27ffffafc5477fff81f,0x0,0x0,0x3,0x0,0xfff,0x0,0x0,0x3,
  0xf7f7f,0x3dff7f,0x5ffffff,0xf,0x1ff,0x143cd5ffffe6afff03f35,0x11dec27ffffffffffffffffff27ffffffffffff,0xf,0xf,0x1037e1fffffffffffffffffff,0x0,0x0,
  0x0,0x0,0x0,0xbffffeffffc,0x23ffffff,0x0,0x37ff,0x0,0xff,0x0,0x88afffffffff,0x0,
  0x0,0x0,0x0,0x11ffffffff,0x1ff,0x7f,0x7f,0x7ff,0x0,0x0,0x0,0x3,
  0x0,0x2ff,0x0,0x0,0x1f,0x0,0xf,0x1e5fffffe7fffd,0x0,0x7ff,0x0,0x0,
  0x0,0x0,0x3,0x0,0x0,0x0,0x0,0x0,0x0,0x3,0x39aa3ffffff,0x0,
  0x21700dfe56b81f,0x0,0x7fff,0x0,0x3fdfdf77,0x47edffda7ffc77,0x0,0x0,0x0,0x0,0x3,0x0,
  0x3,0x0,0x1f,0x7,0x0,0x0,0x0,0x0,0xffff,0x0,0x7,0x0,
  0xff,0x0,0x0,0x5fffffbf3ff,0x0,0x88aff96a20ceb1dfff5bbfff,0x0,0x0,0x0,0x0,0x3ff,0x0,
  0x4,0x0,0x0,0x0,0x1ffe7fffffffff,0x3,0xfff,0xf,0x0,0x0,0x0,0x0,
  0x1ff,0x0,0x1,0x3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0xff,0x0,0x0,0x0,0x0,0x3,0x0,0x0,
  0x0,0x0,0xf,0x0,0x0,0x0,0x0,0x3,0x3fff,0x74fffffffff,0x0,0x0,
  0x0,0xf,0x7,0x0,0xf,0x0,0x0,0x3,0x1fffff,0x0,0xff,0x0,
  0x0,0x7,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3ff,0x0,0x0,
  0x0,0x3fff,0x0,0xc,0x0,0x6f16bd9db051f6a374538bfd459fc34b36a6b9ffffffe20c35f81ff,0x11fffffff,0xf,0x3fff,0xb63ffffffff,0x3f,0x0,
  0x143fff5df,0x797fff27ff9f,0x1ff,0x1ff,0x0,0x0,0x0,0x0,0x1,0x3ff,0x0,0x0,
  0x7f,0x0,0xfff,0x0,0x1ff,0x0,0x0,0x7,0x0,0x0,0x0,0xf,
  0x0,0x7fffff,0x0,0x0,0x0,0x7,0x0,0x1ffff,0x1afffedfffffdeffffff,0x0,0x3,0x0,
  0x3f,0xfff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7f,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x3,0x0,0x0,0x7fff,0x0,0xe85,0x0,
  0x1ff,0x0,0xffff,0x1ff,0x3ff,0x0,0x0,0x0,0x0,0x0,0xb63ffa5edffd7f7f5f7,0x3dff,
  0x0,0x1f,0x0,0x8edecba64,0x3dfdfdf,0x0,0x0,0x0,0x0,0x7fff,0x0,0x23ffff,
  0x1f,0x4beffffffff1c2d9701fffff1ef,0x77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x7ffff,0xfffff,0x0,0x0,0x0,0xf,0x50ffffff,0x3bf,0xf,
  0x0,0x0,0x7f,0x0,0x3,0xffffff,0x0,0x0,0x7f,0x1fff,0x0,0x0,
  0x0,0x3fff,0x7f,0x0,0x79,0x0,0x0,0x7,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xff,0x0,0x0,0x512edab492ba0914ab33a816b3790becd75f937,0x1fff,
  0xd7fff,0x0,0x1afffff,0x0,0x3ffff,0x7fff,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x1fff,0x0,0x1ff,0x0,0x3f,0x0,0xfff,0x0,0x0,0x0,
  0x0,0x3,0x0,0x23fffffffff,0x0,0x0,0x0,0xff,0x0,0x3,0x3ff,0x3,
  0xff,0xd,0x0,0x0,0x0,0xe6a8ffffffffffffffffffffffff,0x1ff,0x0,0x143fffffffffff,0x601bbfffffffffffffbff,0xf,0xf,
  0x7,0x1338bfffffffffffffffffffff,0x8ff,0x0,0x0,0x3ff,0x7,0xf,0x0,0x0,0x3fff,0x3ffff,
  0x0,0x3f,0x0,0x7,0x0,0x0,0x0,0x1,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0xff,0xf,0x0,0x0,0x0,0x1f,0x0,0x0,
  0x0,0x3fff7777,0x3ffff,0x0,0x194fffffffffffffff,0x7f,0x0,0x0,0x0,0x0,0x0,0x3,
  0x3ffdff7,0x0,0x3fff,0x7ff,0x1f,0x0,0x0,0x7fffffffff,0x7f,0x0,0xfffffff,0x0,
  0x0,0x0,0xff,0x0,0x3,0x0,0x3,0x0,0x0,0x0,0x7,0x0,
  0x0,0x0,0x0,0x0,0x0,0x3,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x1ffff,0x0,0x11ff,0x3,0x3ffff,0x3ff,0x0,0x0,
  0x0,0xffffff,0x0,0x1fffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1bbde41dfeebfffffffffffffffffffffffffff,0x0,0x0,0x1fffff,0x3,
  0x0,0x0,0x0,0x7f,0x0,0x0,0x0,0x3fff,0x17fffffffff,0x0,0x3f,0x0,
  0x3,0xf,0x0,0x0,0x0,0x0,0x0,0x7,0x0,0x3,0x1,0x0,
  0x2fffffffffffff,0x7ff,0x1,0x0,0x3341ffffffffffff,0x1,0xfffffffff,0x0,0x0,0x3fffffff,0x0,0x0,
  0x0,0x0,0x0,0x23f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0xf,0x0,0x0,0x3,0x0,0x143ffff93fa4dffedffffff,0x3,0x0,0x0,0x3,0x23fffffffff3b,
  0x3f,0xf,0x0,0x0,0x6bfffffffffffffffffff,0x222bcd0effff,0x0,0x0,0x0,0x3,0x7,0x7f,
  0x0,0x8ffff,0x0,0x0,0x0,0xf,0x0,0x3,0x0,0xf,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x50f5dfcd5ffe97fff9ff,0x0,0x3f,0x0,
  0xf,0x0,0x0,0xbe36ebff8e883cd9fffff68b6c33bfffffffe3c97ff0b,0x1abba7ffbc13fff,0x0,0x0,0x47fffffffffffffff,0xffff,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x143d77b7ff,0x0,0x7ffff,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1affffffff,0xfff,0x0,0xffffff,0x47fdbffe97ffede1fff97,
  0x567f5ffffeec7cc58ccfe2a7,0x5fffd77fffffff,0x0,0x0,0x0,0xf,0x7effd7e,0x2d8fffffffffffffff5f,0x0,0x287f,0x0,0x11fffffffffffffffffff,
  0x3f,0x1f,0xf,0x3f,0x0,0x0,0x3ffffff,0x0,0x0,0x0,0x0,0x7fffffffff,
  0x1fffffff,0xfffffff,0x0,0x0,0x0,0xff,0x0,0xfff,0xbffffbfe,0x50ffffffffffffffff,0x8fffffffffff,0x1ff,
  0x7,0x0,0x3f,0xf,0x0,0x0,0x0,0x0,0x7,0x0,0x0,0x1f,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3,0x99f1618cfa3f865ce0c9f063ffdbf597f9fe43ffffeee9fffffff,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf,0x3f,
  0x0,0x1fffffff,0x1fffdfff,0x143ffffffffff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x37f7ff,0x0,0x0,0x0,
  0x0,0x0,0x3,0x0,0x3f7f,0x1435df27f,0x3fff,0x1d6cfff681ffda07fc9fff,0x7ffff,0x7fffffffffff,0x0,0x47ffffffffff,
  0x1fff,0x0,0x0,0x0,0x0,0x0,0x8ffffffffffffff,0x1ffffffffff,0xf2fff,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3f7df7eff,0x0,0x0,0x2d167ff0cffffaefffffffff,
  0x0,0x0,0x0,0x0,0x0,0x1,0x0,0x0,0x0,0x3ffff,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x78ddfffffffffff,0x0,0x0,0x0,0x11f7ff,0x0,0x1ffff,0x0,0x0,0x0,0x0,0x6bffffff,
  0x0,0x3f,0x0,0x0,0x0,0x0,0x0,0xbfff,0x25f7fff357fffffffff27ffffffff,0x7,0x7ffff,0x0,
  0x0,0x0,0x0,0x0,0x37ff7ff,0x0,0x7fffff,0x0,0x0,0x0,0x7f,0x7ff,
  0x143ffffffffffffffffffffffffffff,0x1ffff,0x35fffffffffffffffffff,0x3ff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0xffff,0x567f5fffffffffffffff,0x0,0x0,0x0,0x0,0x1f,0x0,0x0,0x1fffff,
  0x0,0xf,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x287fffffff,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x7f,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x3f,0x0,0x7f,0x7ff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0xef9ffffffff,0x3ff,0x0,0x0,0x0,0x0,0x0,0x0,0x1f,
  0x13c5a521a0d1bd33ddfffffffffffffffffffffff,0x287f,0x0,0x23ff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1f,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x143ff,0xf,0x0,0x0,0xf,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0xff,0xb63ff,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0]

set_option maxRecDepth 240000 in
def triples1 : List Nat := [
  0x0]

set_option maxRecDepth 240000 in
def triples2 : List Nat := [
  0x3]

set_option maxRecDepth 240000 in
def triples3 : List Nat := [
  0x2f,0x11f]

set_option maxRecDepth 240000 in
def triples4 : List Nat := [
  0x11fff,0xd7fff,0x797ffff,0x11ffff,0xd7ff]

set_option maxRecDepth 240000 in
def triples5 : List Nat := [
  0x50f,0x2fffff,0xb63ffffffff,0x8ffffffff,0x287ffff,0x50fff81f,0x797fffffffff,0x2fe7fff,0x1e5ffc9ffffffffff,0xb63ffffffff,0xfffffff,0x77fffffffff,
  0x11fffff,0x1afffffffff,0x8fffffff,0x120533ffffff]

set_option maxRecDepth 240000 in
def triples6 : List Nat := [
  0x5f5f587,0x2fffffff,0x6683ffe844fff81f,0x143ebbfc0f35,0x25f7ffffffff9ffffffff,0x1115fffffffffff,0x5fffbfffc,0x8fffff,0x5fffffff,0x1e5fffe7ffd,0x3f,0x50ffff,
  0x17ef3ff,0x10fba4eec77ffacbfff,0x44cacc5c9c56d5ea8beae7ffe1e45781ff,0x11ffff,0x23fffff,0x1adbfff7bffff,0x23ff5f7,0x12edb8ea1ffff1ef,0xffffffffffffffffffffffffffffff,0xa02e3d05a85f937,0x50ffffffffffff,0x50ffffff,
  0x601bbffffffffffeff,0x653ffffffff,0x3fffff,0xbffffffff,0x2813e937fb7fffff,0x143fb7ff9ff,0x38f3d06407ffffe3c97ff0b,0x11ffffffffff,0x11ffede7ff97,0xbebbffffff,0x7effd7e,0x16c7fffffffffff5f,
  0x11fffffffff,0x7fffffff,0xbffffbfe,0x143fffffffffff,0x23fffffff,0x601bbffe385ffff867ffff,0x797867c9fff,0x1fffffff,0x8fffffff,0x1ffffff,0x25eb57fffff27ffffff,0x50ffffffffffffffff,
  0xffffffffff,0xd7ffffffff,0xcfd41b90ffffffffff]

set_option maxRecDepth 240000 in
def triples7 : List Nat := [
  0x2992efea5d30b779bd6e,0x17c155f5bea,0x279fee7fffff,0x18e7bb7b05043def09ebc20809ad31018e0456e4f7d5a72e3e5681e,0x8e58f0,0x47fff1,0xd7ffd7f7f5f7,0xb3ff1efc3,0x1561ac4044b2176d21cead5c8b,0x21fe518bbfb71,0x2ab6ff1c2ffea13,0x23fe7e71,
  0xbfffff,0x47fffffa5,0x50ed93ff9dccf,0x3c763dfffc2ff,0x7dbfeb,0x2e7ff9fd7f,0x770,0x1611bffeba4f7bf,0x3c8537edbf,0x7ff,0xd36a046015bfffffffffffffff61f72d1ff,0x846ebfccf04e73e6b,
  0x7fdfcf847e78b07b,0x163757cb7cb7d,0x1affffffffffff,0x2394ff,0x50dfeffffffffff,0xf2ffc33fff0bbac973ff9,0x3cbfffff1f8d2ff,0x8fc0fc5b,0x17fffbffffff,0x199707b079d4052ec77d3,0xd7f93fe74,0x88affbba7ffffffcabcc76e9b,
  0x1338bffffeec639efffffff,0xff6a128b3ffffffff62e2f9cb7ffffff,0x330c77165ffff05f,0x797fffffffffff,0x21689d73afff9ba05a0ff8ac69,0x3dfffff9,0x221fd156ee1,0x8ffffffed,0x4ce251948d5faef,0x11ffe211e1f0ae,0x50ffffffffffffffffffffffffffffffffffffff,0x157247b6a162ff,
  0x157eb0116c7bf16ccd889dfff,0x9eca2e5ff3b5dffdf1429b2664bfbfeff,0x50237fb7,0xaf7ec4f6f3,0x4df77ff9,0x879cd139e067dbfff6fff7b,0xf2f49bfffffffffffff77,0x2d8ffffffffffffffffff,0x88affffffffffffffff,0x797bba6ae7ff7,0xf2ffff1c2a3879e3ff,0x2af9b,
  0x6b912e66,0xf3ef,0x7fb8,0x47ffffcffffd,0x50ffffffffff,0x2ca230e77c17fc7,0x11e97f86d,0x7ffff,0x39fff3,0x3dfe,0x7fffc,0x7e1bfbd03cf513105a1,
  0x2ab68b6c164310ba3dde1cffc9,0x17abffebff6,0xf2d26fffedb7ff,0x29fcffffcf,0xc29e97fffffd7f2f422477feec5ff,0xb35f3cf791290e73fe,0x2d2c7c3b5deb89b7f,0xcd07fffffddab7f,0x3e00123805b,0x6bf9cf2f,0x81bf0ffffffffffffb1e0326eb7ff,0x36bc4f103c43fffffffffffcbc907,
  0x1f92f135b633,0x23a296ff0f,0x143eee6922be35ffc9,0x143fffff,0x47ff88bf,0x2050f5375266ec,0x4ce2ffffffe19fcfe1e7,0xfffffff,0x26bbb935affd,0x2fff9f3fe7f3fbf,0x6ba4dfef,0x21773ffff9ffff,
  0x5ffff9,0x3b7bffffffff,0x1fdd,0x1de,0x8fecdd,0x64e7515c789,0x3f3ffc9,0x6ab7c34942ff9fac,0x5c5e4523ff3f3b3243529ffffffffffffe46cef,0x5668c035edd02dd6bfb5a489effae5dfc921e7,0x3f3ee,0x32307da5f5a7ef07e5b,
  0x2cffffffffff,0x15b9fffe,0x4effbe996863800f0b515c77d3f86279ffffffffeffb5a40b5f,0x467fff5f5f6ffdbffff5,0xfffffeb,0x23cf6df,0x19a0ffffffffffffffffffffffffff,0xd7fffffd3,0xbffffc,0x88afffffff9b,0x2d8ecefbffffed9,0x1f767ffc7,
  0x7b6fe,0x3fffff,0xd7edb35aca2,0x7ff,0x3fa4,0x143fffffff,0x167f7ff,0xbffb7caef,0x6bffffff3ffff3,0xd7b5a3af3b,0x8024ffff8c4b550fed,0x1fffe7fe7ffff,
  0xb459ffc84fffff,0x2ce896fc,0x5ea212f37ffffed69a211fec31dffebbffffffffffdadffff,0x8fe25ffffff,0x4e4ef4c7ac585477,0x50fd3aa4bffff,0x3cbeec7d3ffffffffff,0x5b79393e63cf3feb,0x35c829adfe3bb3f,0x143ff774ffff93ff,0x143efaa5fffff6b7f,0xd7f9fed15d8fb7,
  0x143f5dd41ffff,0xcbc727e,0x3ffdbffb7,0xd7ffd7f7f5f7,0x58bb93ffff59eb,0xf2ebbebbc9f9d3,0x50fff6ffdbf9,0x1bff5ffe,0x16b119259178,0x3fffffff,0x8fffffd2fffff,0x143ffffffffff,
  0x287fbbd7fecd,0x143fb7ffb7f,0x5ffff0,0x2fffecc,0xd7fffffffb7ffe7ffff,0xd7cf7fcff9f,0xffffffff,0xffff3,0x143fffff,0x209fe7f7,0xca0e166a015fff,0xffdfffb7f,
  0x73478d53ab993ff4909bffcf7,0x194ffffffffffff,0x11ff9fa4,0x16c7fffffffac776ff,0xc5b2aebffffcffffffdf7fff,0x1c3ff58f5f,0x7f4fd7,0xdfffffee,0x4457ff1bf309f,0x131ffce73ff,0x5fff9ffe,0x8d4ce,
  0x23fff19,0x2d8ffffffffffff,0x5ffffc,0xe7,0x59fff9ffbe,0x2ff39fb4f,0x5ffff7ffafff,0x7fffff,0x6bfd77f17,0x23fffff,0x47ffffffff,0xbffdb,
  0x1febfff,0xffffffff,0x3ffff,0x8ffff,0x2ffdfff,0x5fd9,0xef669ffffc6fffffcff,0x3ffffffffff,0x77fffff,0x1e7ffcfb,0xbffccfffff3f,0x35fffffedffffd,
  0x65327ffffffffffff,0x173fffff5ffff,0x5fffffecdf,0x17ffffffffff,0x5fffffb,0x3ffff,0x17ffffffff,0x16c7fffffffff,0x797ffffffffffffff]

set_option maxRecDepth 240000 in
def triples8 : List Nat := [
  0x520f65f91e1f50e98171c6f8146efd6837,0x33ebfc50a778f2034f254ccb74a446fbb5d7b1e30ec9db,0x39aa3e99168075a7263ffff19d7cff6ff,0x15985d9b6e03,0xb63ffe9ed9d7d,0x14bb191c58305f553ca846069809b6,0x24ecbf2423f9fc73399a2b877c0d075a96cbec15,0x4b803,0x2b367ae8724f9440430166329fe4f6f8ed,0x166d546284028e766a425,0x61d4f37c23037,0x258dc5a16c0275367fffffffff,
  0x50f39d43,0x25207223e,0x969178ed7f6d5fff975c8d,0xe0ebc381205c9dffff74f9b455fe88ffdb,0x430f7573ff5,0x8690c7861d,0xf2ebb103,0x14cfe98,0x25b2c93cd5c809,0xf2fffffffffff,0x50ffffffb55,0xfece27bf2,
  0x480119a9dd511f6cc4caab6df39808367,0xe8dff5dc9fabd6dc3,0x17ce704db,0x1132bc09f9015540,0x1f0192f3a6ed9937,0xaf9367237db3ff,0x100ad153d,0x3aeb27,0x14b9e0,0x10cc511ff50dd7f7231cff387,0x20a0908dacf,0x5ffaf80,
  0xf7bfd7fff76bf,0x1085a0428b239bab5,0x7b65d76bded,0x15969780,0x31cda58d1ee767,0x181ccaa3,0xbf,0x157ff5ff,0x6be750ff,0x41fcfc0f,0xdcacffd49d094d,0x85bb0974b,
  0x3f5902,0x282cadf6ffff,0x43dc823e9e80c21e7dfff,0x2903c26da7a2ca8a0358027,0xa1fff5bbffffffb7a,0xbd6aaf1b5bfd4f,0xef90913be03be801df,0x557700bd,0x132ade86565cea8e3f2377,0x2d272321e371,0x3cbbe30654157,0x25e5f6fd47c27f7,
  0x1aff3ffb3cf,0x14177fff5da053ffff,0x653fb7fdbda7f,0x55ebd07c2a,0xc547d,0x29c3093aab52f,0x1e60bcef4af0,0xca14,0x11f0adb8ff3bd7,0xbe,0x50e22ee0116c3c,0x50f9379f,
  0x206fc3fe32adffffff0fba80553c7b3ff,0xe4bc,0x4ce2f32f0499fff862ddebfdfd,0xf0dd51985887500,0x5616aba9f263,0x13d32377,0x1430cfd2dc,0x1b309,0x20ade78,0x7c1e135f,0x2315d02639,0x64ae85f4be84d,
  0x19817487874a58d,0x2864ffc24c69beeed,0x3df77fd5ff33,0x230ffcffffd557fff57ff,0x158a382595b3dff44b7535fef,0x8002a66f4be97e80a7,0x12288e7a8f,0x12fbdd67710,0x283abf08,0x29c77c,0x7b557ff,0x3147bfca3e20207,
  0x5093b7b5619ffff,0x7edfb6310,0x354ecd0d,0x27a7c33ecd92d,0x197e6a129ec0a0c8eae757698,0x255fce56cbe871953936ed3,0x71d41165be8b1d55,0x825590ff4bffbbf887,0x5dab5ffffdaffff,0x352b355a551b82b6ab947f507b1ff,0xf58ff56bfaaa,0x3e17,
  0x2d8e8f9fa4d99bff,0x139df8e77df,0x1dff,0x54216,0xdc40ca1d17f1f,0x1850c839ee3aef1f25db51beceafc87,0x5050559eab7f,0x2082bea48,0xb3f9ced,0x3a2b06b8,0x432a6419f,0x1c2f3e43,
  0x905fb200,0x22ff9811f64,0x1afa5dc23ed93c,0x3a7f77b4f735,0x50ffedfff,0x4a030a,0xa1ff27,0xeae3e497,0x3081caa8a,0x157c,0x15677b,0x7885a733d1fff7,
  0xbc8abe4f,0x1fc10,0x20321bdd,0x53ff199,0x7e2357d4,0x57bfffe7939ff,0xd5ff,0x0,0x11e3038855e118b7b3f85f4fb03bf534fbb293ff21e55cc887f86012e471f3ff,0x77a88dfcd5c6a5715a3fa0903ff,0x6ff0ed123cf8a1e127afffc56a,0x2d8a4dffff867ff7131fffffffffc8d3,
  0x6af1fc9ffdbe7b83f,0x1269cc16521306d9a246e7bd7a,0x31cfe30cdce315d029fd7ad257d00f,0xd13865bffba7aedfb,0x32768ddbe0d666e9477f,0x2ceaced24c33b97cc910a87,0xefbad02a76242b91b,0x3fffffe784,0x6bfb4fe26f,0xd7345ec37ffb3de,0x3533f2d9baa3f,0x815b8fefe95,
  0x2209b96bfccbbc893ffffc9d5eb87,0xa1ce54f87,0x185cc86db7ff,0x383ce2b06b,0x567f5ffffff656cf7e19fffff,0x23f28e8f1,0x35fb7e6dad9b,0x73dfce1fff,0xbe7f2d59fdf,0x3d0ff8,0x13a08721ec86917e8,0x131a9f198e030d68,
  0x50fffffffc9b7edc0ff7,0x5fffffffffffffffff087,0xb63ffffd6eb6e116fffdef,0xe64ffff807,0x1afe4ffffc927,0x2d8eeac3dfdc,0x7fe73d61f3,0x1688fb4,0x6e85693b9cf7c9,0x2864ffffffff701757f2ef95b7ff,0x4205ff2b55da78,0x4dffff,
  0x882cc07edbbce971d5137f,0x236cac6bacd7a1fb,0xbcffffffff,0x17255ffffc963df71ff,0x88d782dffffb0f78a1e72a2518667f,0x88dd21bfb2e,0x4d1b7a5401d,0x8bb0f3819e3d,0x90f,0x4727fe46da6dcf,0x1164ac976f8730f,0x2e338853df73f782,
  0x1115fbbec57fe79ff,0xf2ff482a5df92dd,0x287ffffff6e079e4f3f9ff,0x47ea073fc,0x86da34ffabfff,0x6dfddf4943d77c7,0x13d3fffffff6ffffffffffff,0x23750efc2257e8,0x50fffffffffffffff9e7ff,0x7ffdfff3bff,0x1afd536f9fb7ff,0x1affc30a35f2785ea5f,
  0x1d82dfee288fb772,0x20fd7,0x1fdb5ffffff,0x5fbfff387e5,0x618889de8,0x35dc23ffffffffc8d3,0xd7b7cf83f,0x22853fffff,0x203f4a7e,0x40d4823197249f,0x4457fffffffffffff,0x356ff94bc,
  0x1a6b12177,0x1fc,0x61affff,0xefbfe0500,0x1affed6df8,0x32515ec44f3,0x53fdff92f,0x11dbfa9,0x7efe7,0xa04ad2,0xffff2,0x893b4,
  0x71,0xb9ffe67f879e,0x8f6381f,0x0,0xccf,0x2f5ff,0x5a92b9577c9cb,0xbffff,0xbecf,0x50003c1,0xfc9dd,0x3fffff,
  0xa1fc7c,0xe4c2a4d1,0xf0ea00,0x2871a73e92e28,0xfff00f,0x4fa418,0x23fff9ff9ebf,0x3ffd,0x3f0,0x7a1fd0,0x1ffeb,0x132ad3fff,
  0xe7e,0x39f,0x17fc7bfd,0xd57ffff,0x1fc371,0x2d870fbf4f956ac29f,0x2f5faf,0x11ffffe97ffff,0x206fc3fffffecc0cc3d925bfff,0xf2023ead7fffffffff,0x335fd8fd8f3bf,0x23e4ffc9ed3,
  0xc67219343cc6a116fb7b,0x113af01247a4711,0x19dd50094a2392c,0x1019ec6b57,0x161bfe7a4,0x7ffe36c,0x1fc7e39c,0xe5fc013eee982afba7ffc69b6969dedf9f,0x1afffffff5bbdbfe2f,0x14fffefc1,0x1fdff322,0x50fff27fffffffffe6fff,
  0xf59c3f4,0x3a688f4,0x17b3e5ededd13fe50,0x357321a3b3673c76f,0x2d8c70beee5f40d8efa,0x143ab9a29fbe2f,0x1f37fcffd7f,0x97aa4a2eea7fc0,0x2fff69eaffff,0x3fdceffffdbf3,0x143ffd6ddf27e7fc78ff,0x7bfffff,
  0x4ac03f2640c4267934277cb0f,0x556dfffffffffff4e59dff,0x32ffc,0x18713ed86d,0x2a033e4d4fde0333fffff,0x10e96b2a3eafc858c887c5,0x5674739a5f99e7c1fa9767,0x390e0,0x555bfff8,0xc218c4da6f3ff98a283a70f97,0x12ebd491c208dbb6415c,0x1437e96b7fda7ff,
  0x156467cd0ad,0xc98eadb80de,0x15fb7e70,0xce3e8,0x143fffc,0x1a324393eb7e0,0xffffe6f,0x691883fb8,0x5752343c2f1f0f,0x742224cbc7b,0x1fffb36f7,0x6a97d77b4fff,
  0x1e350c34cd7b1cb,0x2eff799,0x4696dfcfdb,0x17dbb7fe7ffbef,0x23dbdc8be77f21d16a,0x11d7694ffff,0x1018,0x1e829dfcb53effe,0x1bf7feef1,0x3fee24b0d6cad29c0b3622,0x17c4d7f24dce,0x65b59fcfcdfdb,
  0x2cc784bd1b864407,0x2ae474c,0x1b07cdffffffffffffffff92dcf,0x17ff,0xa1c93d17fff,0x8fffb0,0x26e0a69fff,0x123deae57c1e10f00436a64c7ffff,0x6bb7,0x776f0,0x737743,0xcfec,
  0x18c,0x1d8,0x3b7c,0xf2909fffdba57bdbff,0xb77ff,0x37ffe71,0xff,0x225a01b,0x88fef1,0x34aaa95b504fe343f,0x4edef8,0x5e67fce7,
  0x18f77,0x6b98e2c72,0x7fff,0x3cbffffffffffff,0x1cddf5ebf,0x17bb92c5a,0x45ff47f71f,0x565,0x17fff,0x23d4f,0xeff66,0xfff78,
  0x11f26d7b,0x356fa5e1ff6,0x1ffc6,0xbfe7cbf,0xe7e4aee7f,0x1fef,0x9f,0x323c,0x29ebfff,0x57ffff,0x3fcffffffbff,0x125a887a87601199bdaa7f,
  0xacd9db3ea78e5238ad9308dacf1d1dffd6dc3,0x1ffbffff77ff,0x175fdff737c8292,0x143d5207f0cfffd6a7,0x2f73e,0x1ecfb06,0x3857d5ffe6,0x8ff9e70cfff,0x5badfd3fa6f3f,0x8d884ff0cff,0x3fffffd7d7fcf,0x3bfff1d,
  0x3372c22479c3,0x25a25f0e681c9ff,0x47b37ffc3cffffe,0x4f7afef53,0xbcfffffff9b,0xeff6bf57571,0x45e782f,0x1afdfd4,0x6d672cb1419480c547808e2402ceef,0x1c75cf67,0x9c479bc,0x21b9f859f5ff,
  0xaab02963b87f3dfbf,0x31b090ec52e40d,0x12052d4ce0e9cac1b,0xc1cca7cd1e4ffe77,0x308174e49dbdeeb,0x97c1877b57b5a0c03,0x199bea1777df,0x16bc9bffffe4ffff61fff,0x2113261fe38863bf8,0xd37fdbf27e73da77ecf,0xd793f5fbc,0x4727ff84ffb6b,
  0x1cf5527f09dd1a3e09dddf,0x1e62d0,0x8e16b0d51d13e77d2e47,0x556dffffffffffd86b9d20,0xf03cffffffffc03,0xfe06d8c6fd089e05bfffb,0x224a9ca427e,0x1e549bfffffe19ffff,0x1c7986785a727fb73b,0x3cfd33f8,0x1a934e09d36,0x728112d73fc4,
  0xf3bf9e,0x4f8971ff3e7,0x3efedf,0x83d1be75ed,0x7978156affd,0x8f3b378,0x71ec68d74,0x17bab57896f4ac,0xfb75f6fd,0x2fd2f54fc,0x4c5a926b7f0e47c,0x35aeddab7355477,
  0x22ccbdaa7eb3f9,0x11fc9ffffef,0x38bfdfd23,0x3cbf117e7e9,0x6a3667ffcc8,0x50fcf78d5c3ad7,0x3b27ff3e8b7,0x2ff3e07ff70f,0x1108844e8b275197,0x6bd00bfffffffffffff,0xfffffffffffffff,0xc7987ff7,
  0x1730fbff8f,0x8fffffffffff,0x386089b338ffffc3e9a68dfffce9c59f59cffff,0x47fc9da0b,0xb8bc8a40047ec3fffffbf120d632ca6fffffffe07,0xb3f73,0x1ace37eca980,0xffe78bffc,0x6ad93fffffcf,0xca0b8b52e97f4bdbfe7e7af,0x17fcffaffff,0x6bff4917affe,
  0x797fffd77fb7fffff,0x1185bf404e0858,0x3ffeff,0x47fbc63346,0xbbf0fbcf7,0xc83d9ffad,0x494cf964c,0x6debd,0xd739,0x42b6bfdd,0x3f4a6,0x5d1a1f803c,
  0xbdf3fbf9ff,0x23edcff3f0,0xbfffbfffbff,0x12ef56ee6fbe587f5c3,0x2fffff,0x3f3f6,0x287d8f0,0x8f93fff,0x3dc,0x1757800,0xb97203771ff6a4c,0x1e8,
  0x7f7f,0x22ca9bf,0x1c,0x3fffebc5cfc3,0x2fffcff,0xff,0x2f3ee1,0x1ae6cc,0x50aeff585ffefc,0x23daada6c,0x11ae5dd78,0x93f9ffc56,
  0x23cff,0x38,0x17ffc,0x3c0,0x3f,0x6cfdf4,0x7ff,0x7ffd,0x2ff086,0x2007c,0x11b5c,0x1ff,
  0x1f8,0x29,0x18a23041e55a4d1c8199f,0x19e11d4546dbf9457,0xf1ed925,0x164e6edfa9ff6e7,0x7d45e3ff,0x77cfc76c74dff4,0x3cfffe,0x59d9b229e03f,0xe484,0x77ff38,
  0x1115a7ab2a8bd41c3,0x143fffdbf85ddef,0x50fad7cb8795b9ff4fc,0x48f89ffd49a512352f,0x1af0cd68cd77ffb7f,0x762,0x449ff1bd5b3,0x7224b8f6ec,0x2ff75cffe6,0x8247bffe427e79f07,0x6bffe4db9f9757f,0x5e1fdab53c0,
  0x23f6e23ad3f76d5855dd73,0x7625d546d98623,0x2ab6f48c1991689755c,0x23e78dce1ffffd770fc,0x1fffeffee900,0xbf867fe97ff,0x7dcf0fe,0xbf9ffedf7,0x74bc86c1f4d3a0259,0x1cff3,0xfbc,0xebceea,
  0x143ffffffffffffff,0xc6cc8ae6d0e37afd,0x179b5c,0x3ef9ec,0x8fffc2ebb7ffc,0x1aede3cf9ffc,0x5978ed9fed6f,0xe2fb5fee8de3e7f,0x77df780c,0x8ffffcffff,0x76cf79f,0x3e8ff38d,
  0x712568aa8881573de16b,0x539984ffffd,0x23fcfffff67fccf,0x1f87e76fff0,0x4001714,0x39af4fffafefed,0xbfc9ff27faf,0x1d7ffdc7ff,0x2cf3db3fff,0x17fdb9ffff,0x3a73e978b64,0x168ad242303c74,
  0x162fac19732c0e1c,0xd6937f978ffea506b,0x17a2ffdffa1f,0xd2f7,0xf1afdeebbe737b3,0xc2e159dcf33e7387dff,0x13b8dc8f42ffa099aff,0xd092fb3,0xcaba88ffe6d76707da4a11c3,0x16d66,0xbffd0ffffa,0x3ffffffffbfeeeffffff,
  0x4f4fffff6ffc7,0xfae7fe56,0x157fbfffe7fff7ffff97f5,0x39bde26e499dfea568be0fff,0x7b17cfc7b,0x23ffb585,0x67e41e7a8,0x97fd5,0x17766c9e33f,0x6ebc,0x12c4db72d8d78df5f008f7,0x60,
  0xcedf,0x5f25,0x247da8e0334feb53da1ff,0x3ffffffff,0x3fdf,0x357299aa6dffffffff878d38d27cd9028f7,0x133f7c979b,0x234bfb9,0x1f79fd,0xa9641249b90dea2f4d967,0x67ffb,0xfd9f,
  0x13c,0x1fffd9,0xb327a9c0,0x3fbcec,0x52152191f,0x4ce2ff32f7fffff94bc1efffff,0x5d5dfa,0x3ffff5f,0xffd6bf,0x1c5b4,0x8ffabff9,0x19c,
  0xd157ffa0,0x1affff93fe4ffbaf,0x5d5db4,0x17fffc,0x3dfc7,0x51bffdde,0xf03f18,0xf7ff9,0xd01fffcf,0x1efcf,0x535dc0,0x6683fffffa707,
  0x2fffe1dbffff,0xb9bc,0x5de,0x4368,0x396bc,0x1e7a,0x27fc,0x3ff3c28,0xb9f7f75f,0x7fff,0x23fff,0x1ca7,
  0x21bfffd93f,0x8ffffff,0x38,0x77,0x1fffbfff,0x1f,0x35ffffffc9fffbd,0x1dfdbfffa3,0x14468defec5,0x10670f8f65,0x3fc6ef3f8,0x43f4272ad7bfc0be08,
  0x9e1e3,0x22e0bf42,0x6bff27b7fccf,0x3bdee7f5af,0x1338b99ac0ddfffff6f3f,0x1035bc5ff3868f6170c7ffff,0xb673cb6c3bc9ea4b296effff,0xbc1aa51d286a467787f,0x23ffff9fe7aff,0x2d8fff0b292f3,0xfe1fbefdf,0x5d0de14fe,
  0x5fffff27c97e79,0xffffffffffdd77,0x6ae3d48,0xbf1df8,0xce54e2b4c00,0x189ba0,0x85bbcd7,0x1a9aab65fb9f,0x542eaf,0x37ea5ff5a7,0x2232064dd0d,0x17e5f8658a2,
  0x23b7fe7fffffff,0x47edeaf6ff,0x5fe817df6ed,0xc8e98ddfa24b66664f47136dbad,0x6bfb2cfa5ff,0x4b72d1b873d5d,0xa4c1f4c74bfff,0x16c9f558c66ae7f9,0x41ca4d81ffffffeb,0x6c6941d7d,0x4ccf87bbb,0x58bafc7,
  0x17c39757ec,0x601bbfffffffffffffffffffffffffffffffff,0x1d3f0,0xd75dffff633cff,0x3b3a77687,0x54a94f97f0,0x1f2a92fc,0x80747bff4b,0x8fe13dffbee,0xe79462ddaedbff,0x17cff06cfffffd,0x10da557f36fdf,
  0x20648d8fffffffffa97098b48ffe46fff,0x5b7cfff9fffff7bf,0x143fffffffffffffffffff,0x5f15fd8f12bfc,0x17b37fd2d2117b8,0x1ccfc6eec43f8,0xa1f93f78dba0a,0x7d2761130e8,0x1e5ff357cd525c8ff,0xbf7bfffff,0x1fffc,0x17df6763bff,
  0x4163ffffffffffffff53,0x4d2c4fcabb4,0xd75952a4b46f,0x1ae14effffffff,0x39eeb7eb3fb,0x7fe79e4e,0x2d9fdbcf27bd,0xbce7abfbddb,0x44c4e747f958,0x2ffdc77f7,0x6553e7046bc,0x5fffffff693f,
  0x73dc7fc,0x1f77b996260,0x3ddedfffff9f,0x50ffffff5d93fe97ffffe97fdadc3ff,0x48fb78bebc73ee70b543fd18bb179ef21b988bb6e7,0x19a0fffcad75b72d334fffcf3fddcff,0x1877ffedededed4bfbfe23bf,0x30ef67d997d,0x19a0cc8a9c018e1684fffff285ffe,0x1fa5107fc933,0xffc9f94a,0xd7b00b72,
  0x45a509ff7b40,0x23ffffffffff,0x1f3f07fe7c9f0,0x11ddfc7fa5ffffffff,0x1c7b7fdbff9ff,0x11ff9fffc,0x23ffe7cffffc95c,0xe2b10260449abc6ef6fc336,0xf2b2e03ffeedc7ffff,0xf2ebbaeff211776ae9f,0x8f6232983eeccfda118463d9,0x38a7aabfae9624f5dffe4d,
  0x1819b8172,0x9305943471467,0x2b7ed2c,0x50fac9a16fc,0xe3c0c2b5f48cbdf,0x3bba,0x11c3ff7,0x1e3748f9,0x8f21d8,0x143fff27fffffffcfc9ff,0xffffff3f,0x3f0e18f,
  0x5e4e7be,0x1a296ddf,0x128e98,0x2e7d89,0x7d5f6,0x2ffdbfff,0x43a0,0xbfe8f7ffe10,0x1aa2,0x1ff3,0x15ffbfc,0x3f,
  0x5ce001c,0x11fef1b793efff,0x1fd7,0x1a93ffffffff,0xa1fcb53,0x17fffa0bf,0x3fe84,0x1aefc13cb4e4ff,0x7fddffb6f,0x115d3fe64f7fadf,0x7d94d57,0x57b02,
  0xcefff6ffff,0x47f6c9edf,0xf095f,0x17fff,0x66,0xa7f2,0x7,0x1486fa,0xba42,0x8d8afc,0x6ffa7b0,0x437c2730f7badeb,
  0x27a1b8ba4,0x19a0ffffffffc9dbffc,0x2dedffff,0x3e19,0xa1adae7ffff,0x3ffff,0x7fff,0x3fffffff,0x5fc3ffe7,0x3cbfc41df,0x35fda6f,0x24d32a7ff346aefd,
  0x873ffcd,0x47fe7ef,0x7bffffff,0xdfdf,0x7fffffdb7f,0x4df9f,0x19f879,0xc33e797,0x7c7dc,0xfffbfbf,0xffe1fff,0x5eebf86,
  0x1ccbe158,0x313790,0x3fff,0x3f,0x55ff8,0x3fef7,0x3ffff,0x3d,0xe,0xdf4,0x23fff,0xdf18fa,
  0x50ff5a9ff,0x17b7e4,0x5fed84,0x3fffebf,0x8fcdf,0x1d420ff939,0x76a7,0x1ff6f,0xff36f,0xf321,0x3,0x0,
  0x20,0x1,0xe0,0x11fff3f5,0x52c1e8428,0x47a4cebff,0x57a880b,0x8e15ea7d98,0x3ff61eab7c,0xdf677cd,0xf93e39,0x11ffd7577fbf5d,
  0x8fffffffff,0x1aaeffe97f66700,0x580f7cfc,0x109c7fbc27eee5c68ffffc,0xf85352c868f0e5b98,0xdde67,0x11f5dfffff92b,0x157fdf,0x1fffaf1e3,0xd5fe55,0x10fda97e4,0x8ffffedd47c7b7fa,
  0x1ae7ccfd17fcfcffa75,0x71e7f1bfd4ee7f0cb417bb,0x3ffd2fff8cf,0x3cbfffffffffffdbe6f,0x74ecd4f9,0x5049b2e6d0da,0x2226a8fd7b53bf3f,0x10,0x90b5aea,0x1ffffe,0xe07ff8,0x443e5e4970d0939f7,
  0xbcf6df9,0x1fbdfbdefff,0x6683f49bffffffd2f60fcff,0x5fffffdfbf,0x1fffbffdf,0x81bf0d2f2fdd653f4544769fffffffc9e4ff,0x3ff1c7ffff77f,0x2dbfe7ffd8f39d,0xa1ffffe97f9fb,0xbfe1c,0x9fff3ff,0xd7ddb8fffffb1,
  0xb6bffffffff,0x6bf1ddffd6e66b32a7,0x1f9b8f9cb4de9fff,0x17ffb7ffeff,0x143fffffffff,0x5e16b5bffa6,0x273bd63bbba7ff81fffff,0x70d2efff,0x44ffb7edd8bfffff,0x2e5aabfff9a45ff,0x23ffffffff,0x47fcafbd7cfe1f,
  0x44da7e9577fffff,0x8efaf1ed838,0x11fffe45dfffc7c7f,0xdebfaeffea74be458afff9813f,0x1a34,0x1caf783,0x1afc927b7fff9ff,0x116dc2,0x3d9fed7f,0x38e1bf04,0x3527f93ff00fffcf,0x3ff3,
  0x19a0f98f572bc29de4ffffffff,0xe4a11ca3a14346aaff233bebbeb595,0x1dfdfbf,0x1fffe,0xb28,0xa7e4,0xbfc,0x3ffffffff,0x27d,0x6178,0xbf112ec,0x28577e1807fff26badf,
  0x1fcfffdfffff,0xbf7e,0x67,0x3bf188b,0x7dbd1,0x7ffeef2,0x1a427cec0,0xdffff,0x1ffff,0x1fe76,0x1fe67c,0x23ff3fff,
  0x22d8ff63,0x6f,0x330,0xe4,0x7ff7c,0x6fffc,0x33c,0x3d7ffdeff5f6fffff76bf,0x3e3ff82,0x17c9fc,0x5b7ac0,0x248aff,
  0x4dabb22f,0x23ffffc91b3ffed8,0x6683fe90a6fe4fcf,0xf347c4,0x1ede50,0x11ffffffe79,0x5fa72,0x11fffa2,0x874715b9f,0x11fffffff77,0xffac2e7,0xbdff6dff,
  0xbfff8,0x2ccf6fffff0,0x687,0x7ef,0x3d9c7,0x1e7,0xf40,0xbe08,0xdffd57e3,0xa29,0xfffff,0x29ffcffff55fff5fff,
  0x1ac9fffff3d4e7ff,0x3ffff,0x8fffe39f,0x50ffff1be7f927f,0x1afffaee4ffffd4b,0x0,0xffc3,0x206ffcf,0x3fff,0x1feffd5,0xe50,0xff,
  0x3f2,0x23ee8effffb,0xa22ed3fffed6aa25bfec31dffebbfffffffdadffff,0xf9a0fe4,0x461f9ffff0ff,0x143ffffffffffffffffffffff,0x2f773efff,0x2e9c,0x11fffffffff3,0x43bfc,0xe3fc1,0xb37,
  0x8ffffffffc,0x1aef1ef11,0x3a1dff,0x11dbff97d,0x2e1bc,0x329c9ffe,0x47ffffff,0x47fffffd25,0x347c2672675,0x7ef,0xbfffd4,0x13d756f5ddf,
  0x5afdc9dffff,0x2facb4,0x11d72,0x143ffd63963be07ffff,0x7dd,0xfedfff,0x50fffffffffffff,0x2fd0,0x1fff93,0x7ff,0x1fbdfef,0x7ff1bf,
  0x143fffff0aff,0x5ffffc,0x1f9e7fff,0x7fe7,0x1afffffeff,0x3ff27ff,0x17ffffff0,0x3fe7ffc8c,0x4,0x1fffc,0xd7ffff,0x7f9,
  0x35fffd7f,0x5fdfcf,0x1ff3,0x2ec16d5b,0x7eeb39fff,0x527ffffffff,0xd52ffed]

set_option maxRecDepth 240000 in
def quad7Words : List Nat := [
  0x25,0x7,0x1757f,0x1994a54f6e5681e,0x2,0x1,0x0,0xf,0xb3,0x0,0x3,0x0,
  0x0,0x0,0x1,0x5df,0x3,0x37,0x0,0x17b,0x37,0x1,0x34b183d1ff,0x1,
  0x3,0x50,0x7,0x0,0x1,0x377,0x0,0x2,0x1,0x77cf,0x1,0x3dba7b,
  0x23f3f,0x27647c57f,0x1df,0x3f,0x1637fc69,0x1df,0x0,0x0,0x7,0x0,0x4ce2fffffffff,0x1f,
  0xb,0x6bdbe7fff,0xe,0x0,0x0,0x3,0x0,0x8ff,0x3f,0x1,0x3f,0x1,
  0x0,0x0,0x0,0x0,0xf,0x1f7,0x0,0x1,0x1,0x0,0x0,0x1a0,
  0x61d24f3,0x1ff,0x3,0x0,0x5e7f,0x2,0x2,0x2b07,0x0,0x0,0x2ffff,0x2ffff,
  0x0,0x0,0xade7,0x3f,0x3,0x50,0xb3,0x3,0x0,0x3f,0x0,0x1,
  0x0,0x7f,0x0,0x0,0x0,0x3,0x0,0xf49,0x2fffff,0x2bffff7f,0x0,0x2c,
  0x0,0x0,0x19a0ff,0x0,0x0,0x0,0x0,0x3,0x1,0x3,0x0,0x0,
  0x0,0x0,0x1ff,0x1,0x0,0xf,0x0,0x7,0xf,0x1,0xf,0x3,
  0x1,0x0,0x15d25ff3fb,0x1,0x8,0x3,0x2ffff,0x3,0x1,0x3,0xf,0x0,
  0x7,0x0,0x0,0x0,0x0,0xd,0x0,0x0,0x7,0xf,0x3,0x3,
  0x1,0x3,0x0,0x0,0x13ff,0x3,0x2bf,0x1,0x3f,0x1,0x1,0x2f,
  0xf,0x3,0x0,0x5,0x3,0x7,0x0,0x0,0x3,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0xd,0x1df,0x3,0x1,0xf,0x0,0x3,
  0x0,0x3,0x0,0x3,0x0,0x1,0x1,0x3f,0x1,0x0,0x0,0x3,
  0x3f,0x1df,0xf,0x3,0x0,0x1,0xf,0x7,0x0]

set_option maxRecDepth 240000 in
def nomatch9Words : List Nat := [
  0xfffffff,0x17ff0,0x11ffdb9ff7,0x6f,0x16c7b91ffe7f,0x68a0,0x3f000,0x4676ffdb,0x2ffc757f,0xfffffffff,0xa195df,0x1a64c10a8dcf,
  0xfff,0x5992dd613b864407,0x1d1e2df5184bda65d6181421087ac19b56b7ffffef1b1dffa36844fe3dff,0x4b46d24c033fff3c7b9b9,0x2f9df,0x155b7ecb17f4f,0x0,0x2a5cf,0xff,0xf8,0x78,0x3a7d2d27,
  0x1aadb767ff,0x81b540199b4716c9ef,0x735349372eda6f5a8dcf,0x861a,0x79390bbfff9fe7fff,0x1e586721f97dffff7d,0x23f9f9d0f,0xa74,0x2d78970dfe8efc87,0xffeab,0x15c,0x1d943bd20ff5c7,
  0x5ff9a,0x6fb,0x146,0xfffcd,0x1665876ef63b7ffe3dcf,0x5fcf7f,0x27719aeffe9,0x3703dbac6ff5c7,0x21,0x1797,0xf7d7f,0x3f,
  0xbf,0xd1ffa,0x5b1fd77fed97f,0x50d7577ffff5577fff7777f,0x13,0x26807,0x2dabc,0x3f7,0x23ffc7,0x17fcfeff7ff,0x1023,0x2c9376e7c2a2e21db43fb40f,
  0x265b0cb7ba3ebbb5c4ffffff,0x2cfdc3,0x179edf0f,0x1ffb3,0x3be7,0x11cff3fbf,0x13e,0x7ffb7ff,0x11f9fc4b7f,0x35fe7fffff,0x42c2fffffff,0x1e057f95,
  0x4456bde5e4ededc,0x5bc,0x23e,0x300d1f462dfa19ffff,0x98,0xb7a,0x353,0x43679,0x1fd1911,0x10dfffe7f93ff,0x3ffee0f,0x29,
  0x5c5,0x0,0x63751af43b02bce81025,0x3fe7,0xb,0x63,0x67,0x3f,0x17fffff,0x3f0,0x67d,0x3db7f,
  0x3f,0x3f,0xfbf,0xe,0x3f,0x1,0x7fbf,0x27fff,0xbf,0x0,0x10e689fc9b73,0x1ff,
  0x3bf,0x17f7d3f,0x59a,0xe,0xec,0x1f0,0x23e03,0x5bc,0xf3,0x23,0xbeffedff,0x22817fdbcf,
  0x359fff,0x17f0243ffffff7,0x3ff,0x83b,0xfffc,0x5fd,0x4327,0xbe0,0x2b0b,0x6,0x2f1c,0xfe,
  0x8a34d8,0xffff,0x0,0x1b23653,0x3f,0x0,0xd7e7,0x5c2d5,0x290b6817fff,0x7,0x17c,0x3ff,
  0xfe,0x3f,0xbffe8,0x11ff3d,0x2,0x1743d7,0x7,0xbd,0x3f,0x47fff,0x11ff,0x172,
  0x6fd,0x1f,0x30,0xbfe4ea7,0xb4f,0x860869,0x1135,0x17f89,0xfe9,0x47f,0x0,0xe0,
  0xfffff,0x3da7ea,0xf3c,0x2fd,0x4730ff9ab9,0xbf7f,0x17fff,0xff,0x14,0x5,0x4ff,0x2ffe,
  0x37425e,0x6a31e,0x37b,0x7c,0x17e0,0x1,0x33,0x1,0x537fe,0x56b,0xb6,0xaaff927d,
  0x1deb8f,0x2f71,0x3,0x4b89b,0x236fe3dff,0xb63fffff,0x4baf2cda2ed63efbe7f3ed,0x3e,0x3ff,0x0,0x17df7,0x3e4,
  0x69,0x1f4f7c6bd,0x10,0xff,0x8ff,0xf8,0x15e,0x1af,0x139,0x5ac2f9f93b,0x1ff1,0x2feff,
  0x7d,0xbe,0x23fb4cf,0x348280,0x8de79,0x0,0xcccfe7674c9860c388a6b1e8cda94f1ebb4c8c936cfb,0x4fd30c57f53b3a880b79ff,0x7b,0x6e96,0xf79,0x111c0,
  0xfff11,0x50,0xeff9f,0x1c,0x5610,0x2a71930927f,0x5ffff,0x844f83ca9757e07f,0x5d,0x127,0x2fdeff,0x3c,
  0x214,0x1,0x37,0x482395,0x1,0x0,0x54,0xb78,0x5bffc,0x5bfffb7,0xe141082b932139799,0x3,
  0x3340b68f19323b2df8827,0xf,0x5df,0x3b,0xff,0xff,0x3f,0x10a0b7ff,0xffff,0x4,0x3df,0x23d,
  0x2d5b,0x8dbb,0x4367848c,0x6f4,0x1d44660ddcf,0x4,0x3ffed,0xff67,0x8ffffff,0xf8,0xb4,0x1af3fa2,
  0x209f38,0x155b7fff009b7fff,0x35cb,0x1f,0x47ffffff,0x7fcf,0x337,0xdb,0x1e,0x23f9f,0x17a,0x1fe,
  0xe,0xffff,0x267f,0xf,0x2fffff,0x5c6,0x7,0x2fb4,0xba6,0x75d,0x0,0xd4fba97,
  0x5f3,0xaa,0x35ffffffff,0xb3ff3faf,0x3c9,0xa8,0x1905d,0x17e,0x35f57f9,0x1,0x7,0xbf,
  0x23ff87feb,0x23fffb,0x3a59bf,0x0,0x7ff,0x10421df,0x16d0a,0x7f7,0x523fff,0x12e33afa9c4b73,0xf3,0x8fe7b,
  0x35f27fab97d,0x16c7ffa17b7fff,0xe,0x50fc,0xff,0x13feff,0x1ff,0x0,0x2fff9f3faf,0xe,0x17ffbbf7ff,0x3231b53febfa8ce3,
  0x1f1df04,0xf,0x3c,0x550,0x8fffb7fa5fe77,0x12c241724ffff,0x3cbfff234df55ff,0x77f,0x1de,0x4a3e34ffebf757f,0x37,0x1aef397d8561a7ad311aaa9,
  0xa9636ecdf1a3af33ac7,0x8b673,0x329cf7ff,0x3eb,0x345,0x3f3,0x1f,0xf7f7,0x3f,0x7,0x23fc3,0x7c,
  0x0,0xb57,0x5be7,0x7,0x1ff,0x2f0,0x6ab,0xcf,0x44f4,0x2ef,0x3f9,0x7b,
  0xd79,0xc3,0x9,0x1e,0x1f5,0x17,0x5fffffef,0xfff,0xde3c256f172552a5e7c27,0x1fff0,0x1ff,0xfe,
  0x1e,0x3f,0xbfc6,0x8e7bf,0xb8b,0x47cd1,0x143ffdc1,0x73f,0x35ff,0x7,0x17f,0xbfff,
  0x7e,0x7d,0x7e,0x3fb7b,0x1600,0xf7f67f,0x2ffffff,0x37c,0x29ef4,0x2,0x0,0x7fcc,
  0x7e572,0x1,0x3ffd,0x3739,0x3b58,0x19f,0xb,0x7ff,0x77f,0x6683fffd76df,0x5dbfe2,0xb7,
  0x2ffb7bf,0x164f7ef,0x2ff908f,0x171b,0x239c,0x7fe,0x1c,0x37d,0xbc,0xf,0x1ac0ff3fff,0x7fffff,
  0x86e4f6db,0x6,0x1,0x7,0x1f,0x1,0x1fc0,0xd,0xf,0xf,0xe,0xb74,
  0x929,0x5e7d,0x5f5f,0x37f7f,0x3ff1f,0x97,0xd7ecbbfcfbb7ff,0xacf6,0xd7d7d,0xd7ff93fb6817fedc,0x47,0x1ef,
  0x17a,0x1e,0x0,0x44,0x1f9,0x3ff,0x3fffff,0x1db6f,0x3d3,0x5fc755ff,0x412,0x4,
  0xfce,0x0,0x2ff7,0xe,0x12f5,0x7d,0x1e67,0x42c2deb,0x11bc7fffea8,0x11e7a8,0x17ffffff,0xd7fc9fa5f,
  0x1b,0xfff,0xf27f,0x35fffffff,0x1fb,0x3c,0xfb45dc,0x12da5,0x1920,0x1764,0x329c33f,0x43f33,
  0x4142,0x17fc5,0x7e4,0x1fe,0x23e1a,0x2e0,0x3ffff37,0x6,0x33,0x125f,0x1ffff,0x51acd33bf7e5ff,
  0x8fde3fb67,0x3fffff,0xfcf,0x5ff,0x7ffff,0x7,0xbd,0xf,0x16,0x224ffff,0x3fe1,0x1ffc,
  0x23fb87,0xd37ff,0x1ef,0x3ffff,0x2fe73,0x7,0x7ff,0x7ffcff,0x3ffffffffff,0x8ffc3f,0x1fb08176,0x23fb403fff9,
  0xf,0x15974e97d5fe7d4c0db67,0xbe7f,0x199d21,0x3,0x1403fffff,0xaa23d18fffb6777,0x8ff,0xf,0x17cf0ff,0x1df,0xbfd,
  0xfff,0xffff7fff,0xfbf,0xbff,0xfc,0x17f,0x22dffb7ff553fc0,0x7,0x173c,0x50c32affb4f,0xf,0x3fa,
  0x3f,0x1df,0x7d3,0x167ff,0xfe,0x3f7,0xef,0x7f,0x25f7ebbffffff,0x97c68a93fffff7,0x0,0x23ffedfcff,
  0x2ffffed,0x7fffc9b,0xad75265f7c7fffcf,0xa4e01b0c7,0x1ff,0x11f3f,0x18bf9feff,0x1f,0x8dbf,0x1a6,0x7ff8,0xf03,
  0x139dff,0x6bfda7,0xe3cfffddaf5,0x225e9f,0x2b3,0x73f85,0x7cf,0x20ff3f,0x3b,0x5fff,0x1625f,0x77f,
  0x3ffff,0xffff,0x1bd7ffceff,0x653cf3f,0x5fff,0x6db6fffffffffff,0x2fff,0xff,0x73,0x6bfffbf,0xbfe]

set_option maxRecDepth 240000 in
def sixColors : List Nat := [
  0x141498498eec69068208d41452e56efb946ddc10a78272b35adf7cacf08450b291e6d0405414eb054f1a76a7ffc2000244b3568f795f7be7c00004a8a8a19d87e7b8be0d5405a29369adf344e001025432eecafb5c4f3c40c853bfcff5934fbcf09068b45049ef0ed68ac465042be9dcc6ea0ddeb000ce5919775022689102b0db7aabb7c2a050a89404dd9b82bd9082663ebdd2e0d6,
  0xa06c6559ac2d3acf154004a4b99aebf7b1de9407304d1251ce373e5580a8600b82eba3befaf8554280a5b475c7bbdaef14820a81ae19bb26cb7b6420a13034b174b4f768a08531c44bf24e9bbdf956012e4598c6f4a8cfbde4005216086539df61528a07a56b0595fecfdebdebc6412c93a451dbb79dbe27cc2a021b992d7a778b8dbf002a45da45cd34ef45980400d631dd2dcd92dbdda409a74c5d0ed82b,
  0x1b40c2389bbbb6cede707ef0088424c32667cf45afc9a8c05d6e982defb783e00009a0b6eeac3b38542025b38a3a7fd4fdc340405c023237b63be05c00c102d26dce4dec10400204ee9dcf5f61aa204a0a9519ce4f0de0088108adcd6dce742bf0282bd546cca9cfde5aa006217415eb9dccfbc2be008d18a2e6a2c7b120181e2b38cb9b7274ad75881d862ba8c9db8a08006bf78b8edbac04,
  0x90b325c93b68fb130000491cae6acdbe782802ba2c0ff7fc5eef72dbb005018d2de9e9358db010110c9750a7b0b6d02400c10f4b9bd92db5712107431e36dbdfbe1b6c00815b8d3bb2d4f7655ec0a01d837a5030db474a20ac276974be86d20021db14bc6d7a5c6da4102b00ef0b1d7c4c000481741c59b7bd7e04202306b655933db86b81020d1834cf62e703c8009bbe18c76b7bde07e,
  0x13090685f66ea4f7bbf80008b2b8c36f4b96d7821c1086e3fcf6b9ede7be10006b12f35d30aaeb876012498aa8da8eeee786b000458a5a7775bdd2905c1c401ddacb53d6da0edf020a691bb4465ddd7fbf158041498bb455498f5e12850040caf42c6df86df9ea0303826eed2cf7612603a2ad2bea498fdfc250896b0f837d93af7684810086059b6cb0fc0bc40c434a49770f6f140204e245775a0b5d13e,
  0x6a26c350ba2bdd8ec3ffbfb4e809a24a8af18ce78b540132545237a66e7b7c240030d542d540caaff188aa5966db06df3f2d6e2b9114473657bf77984310034716b1cdedb3db0314fc51952b20f67ef6fa760500b693347b75c79ef9009060c58a1757b2fdfc2a004026cb98ef657d78a80283813635df5bffbe0021045c4b4e5edab7b033a8459b2a0edacf1fff8185ff5fa52dc677efbbff7bee7af7f7f5eb1cd952b67f7abde40,
  0x428959989b7bebd8ac80020336c493e3be15fa857533e8a37f76ceffd7f55a0b6a8b59e1737dbce3edb5100069d5378d57e150104c334d779ee600af0100368a375723bdebdc5ae0020b123b6b5bd0fb60be020606463764f4df8aa0002012bdd930ee12f80403925bb585677c4be00201823393796955e00900ba19d78db6ef81c0201a34bb0afb36e61420c22d8966b81bafdb0b7d9224a10a347b7c1bed,
  0x80606d8d9f6b93462d002460573d3026ef89b800d4c8b24d6edac7024004112dd76a0f675f0b4107091ce5c5abb7d0ddbc000172b259be777ce251046009db8d9b9af389414452a95253b49cfc14000a0b5d9662dddbefc3bc281150cd473b26fbe7128088a0449d74e0fc0bc0128832b76e5594782404288a2edb631797b0a000c062979d1bc9ee32002008c9a741ebe1b008209546672baedd0a,
  0xa1da241be59c7dd7efe1000452ad31b8cee7a5e040712d995a8ab2de78dac241096d11db1b55fbc55dd92da52e4fe76efcec90142405408dafbdf7c2a1fb429b8a776cf56f3f0c940b6a5d2cb39dbdece134022af8b815d5c6bf2a800a80db2a4edfaee836c04831175250eeb9bf894004325ab13174fadc35011492b5ccddd2eebbe0a05b6be1134bae8fbbc7fe44b1ad458e23179e7e36ec4046ac5b21bb9de6f1ad,
  0x844d89ae2cf0bd7857e1008863c533bf1167000b1c90374f6e256bf10445838abed9c96d6e014195608f5efb77070209242eed132776f62b00420c49370d575dde82b5929f970741bd9bbcf4ad78011112cac2ddb3ac001043034cd9ba2baf70d7e000112293536b3a177e2008192c2cf46c5aa200548a24d7deedc1f1b255ab35106df372eb7814939676a970ef5c558503302d2e4c674efbbf80,
  0x4028876578469ede4aad45552974c26adebcf96a80009ab19b9c3737c31b1498646ec6af4c3b641a221363bd96636d3d5a96121d8b4e07744848d89555dd1f16d6406aaa0ae0abb65ee5500006c031ea6796bd000340d7515d5a2be8a810248a6bf5b52c902600a88bbd5379777b96ede020a4177747bd1ef72fbf150004a450d98b6cfb02f00248545d361d2b4f62610017376c168ee77a15,
  0x20198164c6f6e4ab40141882cad3de2d5f4120a9641507955fef763735d55e6a4fbcaa0c4134c1d9eef39e7efe0031af23e9bed2649ef7bffe041eac643a6691b77d07c6488ad86c88fb7e1dac802ea7a48ed7c36dc484319610f79d7cefc7ade022c02e03cf59e5b5caa510582cf0fbbde35f51040e6fa6fbd7397df108fcb88c34d4fdaf24b6e10421b06b32dd9c3ba0091686a767ccd86db,
  0x14514891966f6bb725560850cc15c9bcefaccb6d88219c4d0b4dce696a8001305b526a2fcb6d1ba863ae647fbbef74fe4389040938a6c6e300f0810451497adb33f2a809192c2105bbbbb7018422ad02437cf738aa04a8006f23df2ede2db6021144a4f4db1bdcf2dba925083643d01ef81e0a086816d86d4fa2ad8125146705d96f12b54000c05c536cc2dbb91006204ed25bdc0f,
  0x6806055bd6d74fbe61b6a0008a1a45711e07e104b536db64c3ba3ae1dd85ce1837efd67a7cf4e5680c40a665a94a9e1ddfc1180578ae8ce6fba36c269a62cb747efbd7be7ddf035025446d559c0f72aa430586dccc4ef977e5b6cc023bab258e9d9f10e8105b146ccbb3b9be0600083096e4ba7da26c2044a40d4babdcde068504142e97399ef73bd7f800160581cad7de3b7b8dbb18f13728486e3eedf7955f,
  0x200a409a0f794fb2d6e02002b02eab56ece1800228c1dbdb745096ddc094102aa9652efe16da0040ae03a571de9e5b6c2834614f635d6678aa00020c0e6b32f5c0f6100b32f24eb358b5b78a00b16f6e7b6def2a888290b94b47b517f0db6124cb692b6bcf7cf7a31257367415e5dfaebf3f7cb5402004d6b93da4606c80b13545133f4ddf7636c2480ec277a0e3776e2aba004429d23a5dbf3caa,
  0xe240f468fadc9ff77c954016c001b3994eb3d2abf8826b79bfa8e935cefec00003120b91a3e9c521051071d4eaea1f7f7302042469223dd69b50341190984d2badec81f3200260c6f729dffffee7e50144ac7513d0d97efbebe556690b47ff4c9f7b7ef6f1fdf8004910c60f4cef74f03c0045b16eb9adbeb925b6c871806a6c7374700f820404576f5cd31f86e0d085923cb6ad992d6c014421c45ae6bdbc07,
  0x44ca0d1a5e25cf4a36d05185409677693d873728062a4b3c3739346d824ba0df9dd38bb75d5dc11ae541fe87dbaed37e0000b10710ee33bbe7877402bf7a22eaecf4d72a82142cc4bdb054ebee2ab500639834677bb777df380030228fee5bf7cefa0a4414c019d94bf1eb981a128324523b06fb20782041921d255e6ef03e142841ca6b9c77db80f0202103b73b683914f81826054dd5687b640,
  0x42200106b89ecef12bc0048115da6cbe6fbee60581c2be522d6a3df8fb955d0463393525ef1dfbdf73fe002a41407a4a69d2db4ef62a393a977deeb79e100501323775b46eebcdf2aac64f1d606a6dee6ebefc004050d4d58373ae6e5f80046085c529bb775d81000013472edd37abc0f8982d84b78eeb058db26042b21c4de777bc4dbc21218ae12ee65bb2a860e0506de49e3df70db54521349af38aede89df,
  0x50b69830d4ddbbdaf77f81113f1dd439d6dd9febb8db7820a8c5a50bc14798db050288d730b671dd306dbc4005334dc91df37c626e0a2a06532c8ceb3bf89d00558044dc375efbdbe26800442c066774fb5f02041b193b3268bbef3709c0898888bd2c8865b60244265698c7cccf9a2a809225b0a5e73a9df52db700420a52233f740d10c30e4578b7df37ecf2b69028d0c77a6b66f7396da042ca112cc4f1b92ab,
  0x1cc6d475467db4edf0f47700118a0aa27197bc2b7c00840a65b17bdbcf0b0022015113d2378b5696a70484ac5dd9724141489f3c16ef4c77ef8d38c80ccb8737c133bf2bd6fac5b5614f12ea8af40040ddc17458db63df783db8486431e19b6f78f7c1f2618f3b8b94d76adf5c2a804061439d1a378e13f000c0a12e76777207c01802834d9cbae07c035200aef5cc4ebcde5540efd036b23fd72e6fdfd4fc,
  0xa8809809e3e6db9f05a4218153ca65f4f6f1749840ad63453cc9cf70a60612e0c30526d16b7249b840d8ace76e2a7802c9c623791cd9cb6ce0aae521056f76bbc54c86add8c0ceda6c52c042aa5573a36670585445120ab8f8cbc35e8050204c9550fbde0c8850961517324f2ebf9e16f0027dc0c0177b3ddef2a7fc8252a336588eaee13d830090a72d0f7bb4456f804020aa750e8ecf09,
  0x41a8d1289337a96dd00849413779b53bdf855cbb02d232b2eac3df786db10b0db85cceadbeebbf782000ac2119693bbef786e000050e58d3debbb820182c93993a4fe7df82f64046a0a0b8f9ed821288498676a3b9df875800505dd22992d7c4d1025038df97a5df60aa0042218141d7bd028021214829e2761ef852040b11a55665b35a702200202058376f01400940c8e6d29b72b6,
  0x244262d2c5a6b8c1beb98dbd64cda13ac63abe8082c03a952bbc776ee0c0449831d969867d786d0206c1b0a1bbc776a0be012c64f7bc3b8dae83c2948ac9d0edd74fbdaf816002831b32bf581fbc2bf002885622ee935ba2b5fcc2c0d2453a9b47c1640410151a2935dc2d5a00818a2ab2663bf0d2008a24a11de65e70fbe89d01540659deedbd9677c534109076b2976c6f7b7055102a076257b2bdd5ec53,
  0xa2042ea3bb2ebf2f0ef491a48b25cde6ecd5f8da044431a43a37d3db62951a14a6b3149edcfef9f9631197298772ef7cd73ffc990820b2196bc77a7c8555a1e8c54b97bcaef8f15804b2492a46d70e86d800989016f5cbc6f78b300019613b35a67de25ec8ac325d248bd5670852300e9379bb9f2ad03031570d3c92cbd2abe2f536b2229dd9b75f0776652c1b4ad09ccb8ab50b92a6791ab32f7bbb5e51,
  0x92c27310f4bb7adcf8260240269747547eb787b5816393232a775f790814146065a06ccf773d21f140906f62cbb65ddf62b4444e099136777cf7c5389117a753a4e53779ec4710506009b8cdaefbbfc4800350525c7339fac4b400284d1f21cdf6ecb6b004010e37688e77b896400846e259bacac7e15c4a24b50b4b5d5d5ec2af8000142dcdd55e73f05f008619514dddaf47bcf05952905636b3357bd3f24f,
  0x80207729145f9e2684097206654deb15f86da00822342a1ba6f7e2b743201530cb9edda6708e0200b444d71b8dc2d7728a4844ae8966fbe2dd0183210d5c4f5b7df8b5d64649656574d3bdd3efa27447b2cce4e98ebe97e8ce80042ba9809ab3c36c522daa9640b3c17204204744e784df72da982641251b5d9bcec8da8104605a23ea95be0da002095b3734329f0eeec700950b6552fbe36d,
  0x84509836d5accde77e55e8c0c4b3d01dd7670ddbf10414a91b84a5ddf786b01130495ca5dbdb47bf02dc00248a3edfaf7ef0870202a6b7d46df4e10040dc2edaf22bbebbb136181200a5ef7539b0b6b00882314ef6067ef12f0222932859d5e52f37197c85221b65568eb88dac0000a4ea1a3b3db0a8242c49131b3e2ddf02121c4d11e9f63b51340680eb5471318a7bbbc555101149ad895daede714,
  0x2001290d765cd5f828002898242765da0bc008161495e773736f8144141124a61cf65bdf857e00105235b234e5d61580183194d33651bc2e8c42a25a976593b6e7f71681050052583ef9ef09b30152ff07deeee56ceede48010c308ad85ef1f7982fe28202352a1ebedfbffdfe28824806dd291f4bef7876c60a295c27b0aeef7dfd1a84280a84f6c5372fe08093488487472e74480092315adac2fb2f05b,
  0x15891dd3074ebdf0da438fc2a7be79bb6b757e36ffe005242543b46da702c040d0b3bf1aefbbf77bf7f00103a49b6d528e6ef7df03c120309548619777f0d401158656e2d5cbb9f5f82848a0c1ad9ad702fbbe0a02020914d947d414800ac46498334a1a010a277271d87bb7e15e41d8b2c7c799b10dac688b5163949b5cd7c6dd4d4a6824a479d2dae80c233c8d0deea5faf4aae00411c15ada8b78e0bf,
  0x941d465b51d476f6f7df150113580606f3cdedbb136258425895b303cd12a4a0885b749e76372321051661306db9b16ddc0849214b660f67ebc36900410c76d61e73f82be0100c3125b4d1d9dd84bd8882812b59ecb73def84b930908651b0d578a86240cb5a1c95b1d84f22020b126ebbae277c0bf5882a519304434100b01ba483b4c7be2a824c43a99c936decf86dd10792950a8ef4fbb46dd,
  0x50689a268c7d3bd42aa00048132a66a7700c000912cae171ab2159014550599a9aeb37a09c801268aa68ed5b7b838019033a8aead86a2aa44330a6e6996b6beb7a7f2a9021f8945427fabbdefbf016b805882a3dc3efbe1200540a50eaa773902fa81cf6296ff7dbdd3bbb2b8e11950278b793df229989c86b5bd68eedbbee15510052e6d837767d8b76f2a920c4d44d6f32d65306d6938ae7cbcf779fd6,
  0x1288b104546d87cb6da133f8195366fb7da554a20007aae76c9e5bed890b3f8ca777dd6de7f000080b8c7764ba9de2afbe30280385cd6ef153e00006c6359369bd169c6068811d95d4fb5f8559a21f903b8efd2df78d200633a4bd52dc18db70008b2493dc68f7be19f01209321d7286c0f4a2b0d15777a37e95ac104a64365e3af8b8db7fc249985d46e6e61dde016582256ee25b5,
  0xa534612ddd86bc52db7e83d3efef6adeeccfc6ff4022028323bcdd51025aa88ae679f5e77b5d01d23e234d5edbbb3297eaf84484194370b6060500d0a201adf718a009ab9102b6e9b1bda6006ca4a7262e03ec434ac0c69bbfef57dcaab40286d33175ed4fefcaace2eddd9afbcbb93bd3ef7e3e7f77f04265505b0d59ac5551a0b10ddb32c9eef154009081a43b9ee7c556003288a3a4c9f7ef155,
  0x200a25c44f6533ebcb5a814165323b62e695d37c041510645a668b58081125d8b6877e73c36c082a4053739edeb51340016482d61d6faf5e1b491090c944f6993df86d54b9a165d557b25ec6dbc010b1c9175139efbe4200901206b343b9e86a6401d58eed56be6f43bf40061b42bd71aa2f96dbc278b116c8c2cd2a9b64d678aa2dbbe7d31fc82888a28e9f3dbdb762cc104e2a15a49d77cad7,
  0x358bb4cb2b55b76e6bbbf2b7f7e004412701ce6dfb9c08d83018adfd73527f86c0e111938f0b7db5cf2d6aa92b8a5235d5baeaf83a04460268ecef7b753c33c014071164ce6f7dee55605822c05bc6ad9f7efa55605891768a833d7c96af8c04509ad366356fcaad2ad44ad6b3dfbd2f76d9fbf086af24d8a6ef6ccfff7ecff024488dc55ae7b6e5ec0f109aa032b9bb6eb77e0000012597634f1b92dac60d4638b194a6d6b6,
  0x496058b76cc4ddf7c20013056c0b135bde0e40121112dd7c5ae6629c4423195dd9693af9f80f04509b055ea4ddcf4e955180099230775da45a82004163b66eed5fc0413075c3cdd96d3cfe00220820eb3499e711e15044f29d6566abf86d88186691785967c3773404d4c2852e65c36fd0309a21aa4bbdbc7d2aa048046287aaf7d660044180a17524d7d955c0103b1359ade6776f96db,
  0x1006231ed9369bd14bcd0415ccc8d3b958ad600906cc16d95eddd14a00945b24bd36f7843bbf0d2568552ba58fc6dbc48320550a7367cf7df168002089762bb74730582202241683edaef82800a4286bb669abe709008a0b355976b69777877402289ab192cafbedef83bb0140a22eee80f6e9c52410405c5662dddf7636c026b00c876a0fbaf110da281176511df3efc0f8284c64c51d1dcf9cfe2a,
  0x41204a2728ebbe0792372d6538dba5bcef7ff7aaa5a35562bf668feef5be030914b147b92df62c36d1a08019766cff3b28db7c504b01ed5abc7be0db4289659c32edcfab6bec00022194bb96a65996d60120aa23686d4f52ab85a03084ede8ddb5efc1dc0232009ae96cad90bf386563507ba7be16800816c94ecb7cdf42210805565a5e96fb9f82a80204ac95b667637df1530132689b26bd5ac56b,
  0x408cac26e93ccf516db04011a5462e8eedf722a0424c0a58c1ecd789a01204c477436a7e8aa809260575d6a91b8b89a004b0a6694ccf5bef8244182649b8b5f78ec56b4198e4c7b47bdf7901e84c84df9b77c4eb7def0db00128916473973b6f60c52006ed665cdeebcdef86e8700407a8cb8f7cb6db660d431ba5aeb3f604125e45279bbaf7bdf7e550281029dcb7399cd1f417e4220c3a68e39cf6fa631,
  0x12064422b523a7de7efe5500d186a2b2369eaee36d021006e44c7599dc4ec50b8cee4b7067776bdc6da208752eab3367d59ec1000026bb8a6cd19ddf150044d4fac71e33d581c0012940e6cc6e641bc004080a269dd76e88fd04789e8b36d9b6fa7af7f2a80145344bb937bcbde4b6d812a02a5b99abde377d955024015724dd2ef73ac4ec082624a0646fbdcef3c6d81443005b93565fd8b6d0080064f3764e9b2db7,
  0x48895a83352c792afb48465038e8e7e6ee0bccc089b10874ad82fa4cb51682c28ebb8555e08f8c88de33bdbc15410690218a4eef889a38d5a24a3bd6bfcfdfc144c4e853586ff72f745601440a90bfb3b4bdf7e777bc41410b25946aee5a6a2ba088014096c97660780164043a4dbc3ce0780064814d9e10f3e13c086924cdda6d2eeeef9e22040901f7f9939cf9f84f204605663748d76789bf,
  0x311a4961ded10ac2afa559454406f7ab6e9f6c57130b4636e09c3b655f742f221e3fdc4ef7de92afa20aa5b2a5827b174aba008691a82b3de77b80b08061168dc53cc7578dbe8018c12e31cb3cf9f0ddf41103b826c6cbb3c957d04201003cfebdef05f20019a050ee8f7705f889310416b82df77e2c80c5029a9ac957cb7f1a901148d162d2ef59e0bf12c013389ef4db667efcab42140308b64c6efe55e,
  0x1585295794e7736f3626f80883634b7738b78ee02f2851036eb0b1eddfafc3bf41256c7518bb3f2d77e55de4044854eb637bf77e2b064211885333dddee2b409184e1858d3f6fdf8291089896b96a1cf3e1b6094111709b751abe656a02050de45de3d37bbee0de425cd3b0366adb6f61483c25a918c231ddbe56b82041971b4f3ccedeefc1dd90696ec92e772ddbdf98801528a8f7338e3a167820318c24ecce37d956,
  0x43d5005b1737996f37df87c9b0594ca9a705bbde0db004c836738762df5e0d40061436c8f36f5bbe0b8048644b46ac793ef0d7805593b28e67bd6f593dc5a84405f20dafcfdf8ef9f82fd05e14c0d9d7a77ac5210882623499bef5e5b6c140d5240da49edbe5b6f12c21ae2af72b5711b6e04902486f2ce2f7e36de87e23e5a6d3db4560468c45a56cddcdfb850001592b25e5ccbef85af080569a523758eded89bf,
  0x8384302698c9ef1fff0a84a02aa1c513760dbd858fb625f3febe5bdef56db782464042962adf86b24113059bf7315eba2d7d0e3fd43e7a3337da2b5c203c92fa05277bbafbe36b800502baa98b6ae7830210b1a30e8b873e0b2006c14cb63caebd3f890083540d9c5f73ebc2f4807ba46b3432ef7df453c82255132e1673e46bdf20436a43237ad3ba95af00947c0d59dbca9ddac55100c05c44737bb6fbc0,
  0x140e4ce5409cd8f770da0406133a443b5daf897f010421ae0a5ebb3835f02064811d8b7bcf70ad7094c69a377b59df78aa0240892ea76a1b7e5e15a02262c14a8b93cf3c15c2a16c80cc2cbdf7da36ec20100596ede7a58ef3897c01151276c22deebb713ef0013e2923311ef770ab840021a4dabd1c7be44be00861a52d69b8ef017c041110b94f23bd7bb857008a4a516361f73eee168008a0930b38ecbde2b7,
  0x510a4c384f550b6b0063105b4d90ba7c56e02c4f0c9b204d7befe1a0801ed2806bbdb9f876e084ec56f60c375ef78add05984fa4c2a3cbcad7214c6fb46cf8f6eeb7c6d7076405c0c13af89bf082102dc9697bdd7ebc3b425034d6867aead6fc4b8300d3653bd65dcb6efa20aa64804e612d6c4d2c0646636cf5cf8aa0022625ae90ede79f0b60e490accdd87a379ef2ab836332b28cb387b5ef7efc0,
  0x9810a2a326dbee6f97c54e85910b39bd6bbebc2a7cb58456e54cd3e1b5900a4a148df45bcf9554024a6b0b975596e78aeb48c8159b09a9bb9de56b8e0ae6548cbeed9def4300825465b0ea739426bc51858172d19abf1b5851785dcd3b77ec37ffe2d4024b612239673cfbe5b54a224b8924fa9e16d67cad3769ad14515d97d7e710109159bb09ee050201f63a693dfcc89bbe84684eb96a6bdf584,
  0x410a28c71b7aa5e25759406305d55df52a67d6b29c6c340dbdaf2d0fbc210801271a3c77b6c470502a51a5a670ef7d96d43412c86371cee9cf01ed606893c6f2d2f792dad5af8d5ccc3fcbb6454c5548812cb3dcd01e028038941b69f7b7cb6d80850017a72f67bafcab39550c93d01b7792db600a4112ba4c7bdbdf9558040d58e13984b5b44a02a65b1379a7ee4ad6d8349a6d996b731dfb84,
  0xc68e0ce270ef5cb6d01220e22e522ef7c5b6c0a01231b4cbe9f6be55c008d04e167769db602c460a115246f7dd95630028e0fccef96794ad6bd22f4f5ae6f36db27f5b7c0834a0c45b69e7ac5bef0418498d3769647eec20a214d01b9f17cdfb8262042530409bb389bc086c10859af177dcaa042d01b5d95ef77bc1ad8080281bcb3cddf777e5b74025860ade9366fbef7e5521a322e2d66e2777dc1b5,
  0x503092b8b57d97cf80c901265dd0eb907efc2b802149bc0b5ef36dd18201410da6d32576737e04104282acc91dbbecaa0081a835e30b7bef16d60c13416bd493bcfafa0d82a4832c1b76b92a7a55b0408211752ca85fc276826b11bb7ae87ad2ae82200e5c58e7bd96703e01216dc8af1959cbcb6a0150cc92f435c752dadd41a091cdbe4b5b20a0a16ba5d3deb36405801990024d6beb7d3c33,
  0x1aadddcd67eda7beddfef7f71f7ed809831a5ab9dd5ef0540142025ce9ed8b66dbe15e0c08648b559c7bbdfbf0590a80ed4357b5ece7bd8288423815b1d6d32b5b44195874b1991f771550076c0455d9f495b7440a66075456d395ac0c8c12c541ebabe1a010e197156ac97bb6f78493212618e59db23de2204821837b1966767de2ea088b85554b86dd4fb86800989ab2206cf2fc478822213478b7af7bfbe01,
  0x100433059aceb1cf03002a0ecea8b331bdbc4d8010815b4e585df69e8aa06422596b9b596ceddfb8aa81084709ad79dbebf78200430a26f483b6f4b5b0c100816dcb5317df96b421902ca5ccc45d86d04485284774ed959175d081284c6db2966c78aa007045715a9ddafdc8181011c32e6e92eefbcaa4882c09eee8cddcdbee159d0a04d8a83c75bde0b7400aaa7a2e364bdc1bf5244824626e540f,
  0x2002535bab07cedcebc2ac2742319d56d62bc2db700288605e529afaf95b600429085261efbd2b6c091010532992beddfb0502226234acc3addebc4d8001a21398b8dbe6855c400b0b522ddb7b39efb040a48452a8645f461ad00200d721b4d7d8f713a041820293379de7bf2a80045128e363cd666fb1540089836b9641ee7313726120655d2f5cef80408043236e345b36ce2a890528530dac8ddf0b5,
  0x100528b6d699b7381c450210bf61eed0eefa25e420470b758dac9ddee25c00a905837179162d6f8144de6a52056e0dfb7e624c89a1bcddd8b5b02c2925b7ac5d699f796bb8038109b78f4372cf796b600063346accecb67db7e15000c0df346332cee26f00826d669a136f2f88fe0092924873917abef05000225c63557377890e088cb6e68f2d8ef62a8081aa45701cdddba9c1bf0444035d3c5d856df04,
  0x1535157c21c57352f2ebe048250da1ca9daf3dfc000127b7000d73bdefb2d7c32390185c99d5d79fbf05a210ab445ba85ef7ddee389f70033a2b6c49e96ad88ff0163db152ab1d454010af03bba6571774e26c0128c9c9b561e1a5b7b0216c0d08a4f26cb6bf24c0286af19ef7bdf0dafc401a19e96bb58500400b064e78bb9b73f6082085d849bba4deb3de70aad8a828e712b5686cc044244b54a93b76f86d,
  0xd12626a675a3364f30c5062320c4ebd93e7e1054a829d3155d95e77efd7b6fc2048a9754321ddedf78a820c0fb44dbc3bedb855d0080cdde76c9b8f7e29040c1b4051bad7e8a45070361afa4e77df65b743d049d106ddf1edbefc54d8b40683c0773af7e5af8004a42d15874fb577e03670871ca7673f91ff167a294cc14eb36bc742afd420285abdeab79ef7e8aa180234e60b1b7bcfcabdcc120d070cbb9dddf96be,
  0x12cb086c345e96ac0a820538ab7971b7cad040565d06d2f310d5b812b0b9896dad242681e0ba2d69c1bccdef969c40016a49d1cedb1d7d290208ad0a941ba02b009222921969004000a44c28db9d7b057b004945e8d3a73f76f0350428c4139b29c6ef95adf100cdcabfa8f37b8174228cf2bc0cd3c79f2b41c955e4edab7b5bee557dfe79ef01460ed869aee175c53e8298c132e96dba09,
  0x270511b8cbbd63a791b5f80342b153c99ecf74aa3091624a95ac2f6c6fa0000622dcd98767d86fd8801c663044c2f6f4752bb161d3b0b6dd3795ed270a966c2ef334bdf7e1c800011d21b7759c5e0bf0002051951d9b7bc07e41778d7b5452e84bd013504c8c8dd3b70998e433b7aeff31aef0eded00241050c6ddefc08102083574d3baf7605f4210452119d5769f12000d4a0c8b3774f035,
  0x9120060a6f2cfb9e45b211530545b49cdbeef9f9240809ae49d3ba7d7876c0089b5887df1397de36dc01308703b8ef5baec500450a161e9af185adf4a986136f6dbbd6f9df05448c6849569e73d8db440bb275963bd3bdefbd8ad0002825f9676e6dba8abc0412cc89cc783bc89f608024686eeb79eacfc4800421589bbc766dfc17b08050b6f2eb0ad50010c4c5855bdd630a80008a0aece6e732da,
  0x82c8c6c37475b5f8561625d15b2adc33bdef953820005d9a34e66ef0db08900127aa6733af81f082a01555874befa1b818a026b395bee7a6e2d400006a2cbb5c37a1db120c66e166fb1bddd30006a80653352d3cbe81f413853f44dbc33d8e7f80c295afe5a0b4d67bd487c008cc8cb1da7db997456c00046852f4dda75c2001584a46caeabd71ee55f0041a050f6dedb377f0485011a111bb6bdf1e9f05,
  0xc88d41593ce4dbeeefbc56c3a250aa5695e63b5f614150a03adb2dd85f7befe0800ca0aeeb4593b7bb0eb80a02a0353d574f609a000011ad66d0b81b60015a1b764436f79d13700900409c3a79bf0d4002625a526534ee15a0a2a2652b572fb8a0001b018d5974e5e26e791e29c683756fd0ba461500522dc7a1f85b8025900c263bb7c0be8289da2f2bdbd60ddffd20559241e432779ef2a7,
  0x230502224cffed337e0b462a91892ee1ef77bde0b4080c0965117ee8e1b625809adb99af79d3715400502950eec7bdbd702e4a842f55a36abca3f834240651cabe6e4ce3dc6da099db932e0ee79ffb81f004301b4a47d57dee1db03941b6e9360d77b7de36de8082e0d77b2ceefbf7c07c83229ac3f70ecf39fc0f880590cc65b1b69ef712db44160b091bbef92faf4008a426b87256f47b81de40088242d99d7fe9ebbf82,
  0x24181473ba4d6fceb7f0686f04b131ded45f77efe55d20110b023b9f0fb7b10100993b66a6726def7b8080e1212772b3c3eefb0118908eb6f34ee73beee13c285a2adc867b771ff91568384937bb294eed5cfabe2ade00fe173294e57e6bf7df956e0fdd0b85f156fb8ed7e1a82a682b59a9b9dcfaf906544a91e7e6836b6fa157f46214889c6db0d9bd6da0087054ed49b6e9d7efe0824007b8ac8dd2f7bf7e2a9022c5cd49d7a9ddee9de2a,
  0x9174c4b22de1efbbdf7b15404040ae92b86def21af0a002229b13a7f0dbc10908b36e58e7c3bbd08948faec32dee856b80284502de14efbc4dc00130a9c966d4b7dc36e04069412dbe2f743077004552383574e2db804149826eeb07bbcee1b600041a129637737d0680c02350b6d4e6f42d40c545615a4ecda0b6c60225b00ae9dee2a7e4e2c60c3b67d959c90154dcb039776c2a7,
  0x61102b4d3663b1b6fe25191c60a34e6fdf2aa1dbdbd339fb4cdcd7ee019c22b1376234e75f8b558c2146d0073712da242908cce8b37b62e35b441815281e6bb4bfe07c64c071894d8e3def80c0c45ee0ab66e9436c20045babc5c666eef7e2a822100dc5c734a6d7134202a453764c97be3dec4ec8204d90756dbec9efe289051a2836a4b70f629000c8578b4bad76ef5f8080c2a08bb26defdcdbc29,
  0xe1051147d866fb7b8b00109897baa98ef7a5b6e50448fa18f773cdace1589044560a7abdf702e2088d4e567eaf9f636c00a0e8821dcfb9f8aa041041149e4f5ecb6d3cfa8c2617573ee1b6903849994036ec2b5d04044bb2ce69751433d23418d453bf71454000d309c66c3d7c27060b926da62a4b995ad80210e06ad9374b7a8420842c6eccbf7f0db8009bb86e5a570f77caa,
  0x2042816c3a75ebc36d1210a14da377cf9f3e1984112828a2f7eff7dd76d8adb68e6a3387dffef76fe0e025002a5766f99d1835c04a80724ecbbdde73f0e74150532c0daf7bbf71b68966f21ff76f376bd4bfd0985004374d9c2fdbdf95440950826e6ced50769c199852d9d4cefb22abf01486a239897bdbbf2db4b16f2c73b91bdcfbbee4aae48470a79d7eb23ef96ac088ca66641edaf7efbc4530a2d8270d7abb3cb5b,
  0x30065176f2d73818004d94cf2b7cbcf52db6312920a1dd955f70002417615b65768edcaaf8502a12b26c667bd8eb840001404b9de6b7d84e61a82b99a73ead18b6006a4946a74e359ef04a50042440cd8324208a615d47dccfb9cad648269a2826cf579785aea401342c834deb84df0336cb2908b6b09bf00926c06ad5f775f6f7e376c4158041d97bdd3af7c6db8020405ba5161f41b7,
  0x4ca4211b09f36e8ad78018988eb47b5495b7000816a19d2bb3f6fc331092988b06ee52a7e1325682c96a6552fdef86c002632268d05cf81ce00894299089e7cf8b3a02250295bbee2f2a28411165857575a39bfa00201550c335dc2efc238120818a47cbcdbe2ab1c0282dbde466de7eef8aa8b058e130eea790fcaa6403503bd4abe3236c008830e0337db7b9c4402285821b7734cc0,
  0x81048d9bd26e9e7efbe2aa020ca15769d4cdeae2a85200d01eb1a9aefcb6d5320a2e1b1fbbdcadf70202401184e5dbdbbcf03009047205cb59e05080d45705e2d7c6d98400d81bca27b41b6880049771697735ef77de425001023a2cdf2d8ef0571c030d49af35cd4fc4ecc46609537b46cad8090212a241ebac1b7082810da94da37840020204d6ce6ed5f00c211426645982e29f,
  0x8589025d27999c5b680202a5ae46f531bd05004114b231dc3df776455380405932f99bb9ec55e00101904e6387de0d8022306bb862cf775e0c01058b14cd075cfb83600244850cdd8fddddc1b0150a620f0df37def5f1bb740280b7b8d0cee67e1b40402b758a4facef7b0dd825104d4b02ae2fdec6da0280a497796d7bf3c4d804a32a0ad9c36a819a417dd55126467ef8868c04daccd2ef79f761bb,
  0x2aa5a511595ddf17224110689df4ae3dc5adf82185814d13aeee2db790095538055e9eb14c3002aaa20956eb98a0c8685356525d68cfdf0800404b2c578769e0583002cc3aabdc67c4d000c4368698d72faf78db002942598743bc76f89df000aee7a7c2efbbeac36d820310b29b9079d788c0848bbd529b3d9925b602401ab90dd5af777589d802a2568874e6fccbb1b6e48a08113c66a9bf7e5b6,
  0x4d2e76535cd5eedbd1b3003a264a5de77aa60b398006e17bfd6ecbb9e3d70058a2f1caf54f7ba46ba2d03a998d967dd5d6fe13a42988c6e29bd5c426004db0934967abc7bd15f41c42a6d09317afcfe22004325825b66f76c26a3015c5dc3cfe9cbee2b78000682b92d35ce110020a32712ef7aec78cbc0000b2b0e8dd37877bc01425c0a6dbdb6f1360016272cd13aeef62b04088563b23ba9cc6bdf,
  0x8ecafc48a6c7b6f955812212e076a2e32fe284608e833bc4d9374440053b90784fb1ddcabedc22d1a974530e7e12092860d235c965e1b60ba4935113774efb655f6ac26c0accb1dd6779c4be15456d224eace3709f80a03414a6ee7266ef8aec50422c236633b3dba280815802c774e5dbb0a86121e2029677d3efff8c8021621c2999aef77df05649b85a4a7369ef7505178e0374dcbef85fb7636fd,
  0xb0240425d8976eeee26c04a90497e261b9740404a1c55e29d3b7e5b58004052b5c94e6c4a014a152c68ce477bbbd0921a078d32a9accfcf8902084238d72df2f60581808e09bd725b3b72ade481b1484dbca71cf8dac1808348b8787a8960a2812525eb8dccf0ebe0081ae5756effcdfffbf8b4a01856e05e92f6f3afe559ca608684e8bb816103059c39dc755d3bdc4405421c529a2abeef956f,
  0x8e810695179b4a55a2842b3b18b274e70d62814699488ae6ee0da8821b16536f0977bb7cc4410910413386eb2fc4dc80b1109666b73c080882154dc1b771fbc0ff371dd5e5b77bf7fa7dff7ebf20844accae801bbbbbef02180230ab5bc6b90a0028c25762379afbcbc6a800905c173d557cfba0d382308b0dd6a76e7e71720420c2576dd4edbb9777f0405807d5c5d7719de16800220ecc37771cf616,
  0xd3982d634cbb9edee26f80113415a92ba3ce4fc4fc0c09a0f1d8b65be78ab3814d297702d5db5f150001056c64375d7bc36c1a0d950ae1de6ede7bf05010a0ae524ed8eebc521012631e572d1cf7e0504402aca2f58c35efcaaa224872a62e52bd77d7ad9100830d5cd2dd8f04850006237a3a7b5f96db20890b025cb58e77bf2ad012226143661bbbf2add0e1569ac954a9855a90a1373414db5a781,
  0x11008374663cf9d7bd8dbd808215682de4f7bc6c26044439b58c6e977ec3bdc01c06568c77675e7f16f0080684dde19776faf95689a0962677432e77bf84fc1b814caa1a6766fbf8a5020b21336e99d4cf3c1124646e0361a7b7055d3080997e336b3d1bdcfdfa024316c1a330aee7bdf79f208201329bf2c5abdeda381e1107515a31676e6bebec59209152484b8ddbab7e204a0226eb562f64f5bddfe04442e5aa3962d9d9f457e,
  0x10a2a0a517762837aa95496b71585b3dc155000300ee5d971b6ee9f1500dd268296c3b3de78cb7c6250f6c5376eabaef6eb4004eb10dd51d1c9ef0aa0886c2e4ae4b2ebdf781ba0912e2e774b5c917202304277fd593f7fd503ea0294c9857665775dedc054502950881df5dedde55a0e1a32ba572c5357d8da808ada371a70cddee7e2d92009ae51ac65cf7a13e071835faefaec4f5f7bf03f02f8da643ae8f9e73f3fd5,
  0x20a2a02b1bba88360545a650952dd77f955042b046ad374af5678240c0043f799ae6bf9f57e12220b6261baf9e875c805282b2997bb3e3680022970e0cdd9ecb5bb05119c215d934b5b0d2a92d8d164ef4c47c2fab6d74b6368ef7683ffd601856b72ddc71797dfa0e0423dc3f105b2bf5e2ae84965104555bbbbe2d300252158c56d3bdef0a8005426b18a9edeaf0d600426361b65db3ee0d7,
  0x2ba69e5e215aef3caa04071a3ae13dbada72bad18facaab0bbde3eeeeee246044ab1c0deb5deae636d088c44d364ac9dfb7ad89be854288b3a4bca466fe484161ef54d6f5f68a522400e2dac7777d06d044849531cf2773dac6d5d10d94d710b9b8ebdf7c6d409b506cca59df2eb45b00a8084ed5aa6fbc2c24025ce207235f7cfe1244019286b54e57bb1b77011011b4943a33f0eee5250435aac3a6fadfc5a,
  0x204c18c54307def47c338084590e5276b72ef8262164486a6dd35d6ce655408880857ad3bcb5bad301b9efb5352656ab2d4faff2dda6fe5b3fffcb602a42a5cb5f5dce35488a01636f199cec16fa124210362eb86064020045acb7716ac85124e91d1880eec008201059f7186d012502429b5a1f61b604ca2252ad59ef58bf1bf5805562de0cf5ced85b571310320379dec6cb6b,
  0x5161621bd906edef2aa2825418b9f965d97c6ea501322c0eb8ecfd14c505186b84aeb6c2dac680ea6401f5bd740df68039c3b1e7770aa092038c605b67a655b001573404f379afbe56bfe4c2dadb69a88cbda80145a0b4b3696bf2dbb40c231e43325b56f86de04542ca5bd53c7a15549420dc497967ac78900a145341b6af7bee3b6367201081b1c65e9f6bf2b4001592c3d36ce9bde5b5,
  0x113132a84cc6e7a05afe00d55536416adb6c550d04c96650eee9e5f45b7841606dc834bd6e7b1104286401c5397cb5b24293564ad8d29cbd86bdf556ab1aa29d5daf7f5e50411229524ee1e61b7dcad5270606faf748da8210368682dbb9d0bcfd494a632364e25f033252b1606bad43d70eee8a950c0766d89efe1dbd85025686333d7e29ba443a457f45d5a0dbdf8a91534a763ed71de03,
  0xb4061b6b69f2abaaec1758a95da7bdc0700903864ef4bb9bde96b6c0b9593c5fcea6e36e0058a328671767316d60474266915e8f36fba2502108edcb17acabebb6f8880241c8474b76fa62904424717edaa56e3e110024201d3db2ddc2781034618277372ee09e0c156417df61dd76821c22cc14e699b67b9fcad41126e11cddbcd75f6cad621099f931cdadfff6f7bbcaa400540d74a4ef4b155,
  0x21842c4b5a772b58b818611bd1bb7cfd076240a4a387963d7bd9c5b148c84623599ecad700840172ceeb4d2b5d5314e4e28e2dfa79168b00c25933907bc0eea0598a30d4b7b8adfb801104b289a4fb795b60821511994cf6fd2db41068318a9485f7e2da8124469085bd37b00c0a6230637b293dcf7e56a02206d0cbb65edb562cf1428b1a8d34a63680003310ddcdb6fcf03,
  0x209428c8305fe97bf0302a00145374dd7e56a08850840e6b749ddc1560094686cdb5cf5f85200149d38a55bb5660600660385dd91cdaf96dd8e80e7418cddddfbb1364430854dd58f03f8b4043112356f593baaef88a441e94d791e66e2a80144070ecf6b4dde0980081a6c8a566d5ddf52ab04513869cddcb4eb656b8980a28b595f7fe778aa0050905ae9aa4eafd955c59641ae21fcf3e96a,
  0x7499a919eb6c77b0aa000951ca5636f5ddfbc5a80422091b563c7b7c2405d2296c9699ed2c5400c506cc6456f7b9af136581408a9173dbae6d70105965435fd5afcd7dff8b6f01c41751b7b5bee277784046abc6e1bcdbf7e15808012b37a663ef5bcada0252a08a8cdcdd397d8ab00420db253d366e7b0920c52b94a96577de86d80200c12b8db4b7d8100c83003359e6e81802a4c50bcb2d9aecb6d,
  0x4428c86c8a50af0dedb020e93ab4b7cf5f2bed6209c33c9b79b5bee1ac2926c7aa605776787480c44c633bbc9736b87b0501366c1b2573dfe5febc8004871c276e6bb12c41069455c8f23de2bd4182f202cbddb76d8980081a987e597eeedbd130513326cc3532be59bbda00051814ded6db4c0c2242986e6d87313601269b71837b3bbe23c014432abbcd9b8d772bb600325614c8b65eb96db,
  0x124404962197765efb83126a5e1dce565cf9b120043412b834dbbbe8d7004c239b947a5edc7c6b628090ac6b72b6af9e41498581accff996df191727c44b09eedad36b72cfe080048d165bb5b561df12c000864e2daf6e1bb894000b0405c4dcf72bba11a5035d2077270d5c8209891333ced10501100c2133ab8d35000501509ddb71afbf06f690c1929bb5d2d83b66530c4cf0b395c27b,
  0x8959eef7136db3bf3775ebfb5edfdfb95dcb1bffae7040898016379ede770508021b70554df3b7b14c0350848eaf6c8ee27b20c811b2c7673faddf6d0b45001026c55f7bcde0a02412b097954dcde957608f81ddcec87af57c6dbc821b9feafbca59f7a5b7d889a1008aa6e73be220875418292767ddf957d9b024caf43b5b77d8502921a4a54a62f77df85b4ad2499052e4d75f435c349c3c178597bd7def11,
  0x342488d1f57afd7fbef8cdb204e324d8addef036b825202e785c77b51b6c8c086486d6e9ed80d400a1a5b023cef78aadbce02be0eeceedebe5d7ec120320cee8c6dded8e36b72890c2b62d7961d62a05f225cdb4d5b279f1119144815c74ad5cdbae22058574f206dce77ff7bf95d4f6039499b2bcfef1f5fe0138c45368b8dd59e32dd69220a8e2b2dad6e596d6602c06ee4a86dd7bf68dae0058d42b3aaf77e6faf8cb,
  0x1428a465de9ad397e2db6300963286b259afc1ab12600bc9b39b77ed2ab1522c313235c03bb1c6869f1266b9befbefc36d8388812c347bb97bbf0dbe251aa0697b693beef00310614392b387d7e36b404242b903c7dd7e5759050158932cef8090a230606e6b46ed78dac2119cb08295c5b5e011023785d2ee777e5b58fc235575589bd6b4fbe5b5840b90761bbc76f6ebbf1b6e100c0a58b31acddef89b,
  0x240e88360d4eebb7caacc11b81211e36ee7c281023230f0dc77bf45b6e52225ce39ad4dcf42d8021240ddcabadc7bf15b242164c1baf6daefd8fd38212b419d509d86d80836c13d07dedae5b50624154652d2bb41db8408282bb3373d7ccb6dd22080eb396c8fbd876e258023daf5b6bfdef1c5ae824958035be74f4cb7ac4195c875c56b1def595ea0532e48de1a75b73ecad7988df45071db377656b,
  0x7279866e0ebb5edb4c5484434462199b9dc530530341aacc5e7bc5b6e00e0fe2233767b7df7f2d6800284ab55edbc351194412357e2b9be779fbdc0d90828ab72e9197f1dfb7fe18166e766d5b536fcad400140c4d3ac918f3604895097a4b97b596d70081589b44dcdabf2dac48620854cd99f236dc11a1a716519f6cae9808ccc3bc1bb2775cad60b060033ecf3df6f95ac042501ae5eb82f72db7,
  0x1209610f673b9d5ef2b6e2502c81db353733f2b6c10024185ddedcd9ee0a008130899a6ade0300a81a26e84f7bbd4b5a0148d989b795acd9eed2b5004948609662a7af03016024b433b3775f2dac441086b6c9df377e4b6db0a02ae256729d80d4051bd15e4dde39b3caacc492158b337740351204369247a22db0c86013ce9df579e9182018429bd8b5e7b07602414198577b6b67bc1d,
  0x385274c70c1573c1f44805195659cbee9ce6fc0002b1a312f4867696cc032701cc9ff274ee65b5c2204805493cd2d9f8610a728d75de6cc1b3102b03b88e52ed7548c2428b6014cb11f3f1b38c003a12fd3997eec6dbe4618c4e33827bb93e556013dcd63052fbf2f4ab7e1109cbb3e8f0afb5fdf8880d03092d56378df6f714f0909361621cad7bc5bb4140c166a52e55dba2600016136baaeaccf3e13,
  0x760b166112f7774fc0804d49290e346deec10244a40a31bac6c1c040e98b995965f72f6fe02c0e67ba887acf2e89fdf008a150d49dcf7b6b81ea9252c40a7b5581202100b9d9da99599880648f4b5db62d6c505e4c9a55f0739cbacfc08a36059a269ef796ddf0230839c6ed5e7c6b7a805870050af3bef2d9808b5495319fef79ac57602128d9c2e54e6d83a0808406d026d5c5e7d,
  0x1184a378b926347de5e36e122b4170b5bb1af4fbc2302410aca1eb6ddcef0970202139cb1dae65f71580482ff1376ed6db39c855804319a550dee5c77df65541000b21b9ce178ee15f00a8444daceeed7dee282100a536758f47be15801522e89d326abbf15020a330696335defa5b382406f4fdc6f1906cf821590038caeedeefc07d08a869bd5378d8dafc041a19dbd51e986dbc720568990e7b6dcf957b,
  0x430b082578e9bdb3b800066c155287c73fc2424111bff51df59e018200819b2dd9dc79f615bc012468cd9cb5709bdc17c0100b542f71eeebffbf956010837469748ed0262218305aefd6cf17ec17900210f39b47ee9e0b80270322aec1debafecaa00061a8b5898bed08c088325c2c5eae27defc5415822d126e66aaf8daf00088613d2b4ded8a78400642dcceda6f3de23808516a57134e5bf2d6,
  0x85210ca1d284a0228266596ee63bbd4aac200d0269dd3b1b9c078a05b1329152e3dc1061414425bcb563be15210da04d8ca1deb782a100c2695489a1ddf090408d4a26e297677ca9940ad148e2461e555613a6b5b3482db08c82766a10bc94fd826e046a2362e5267b7ef0b5e5086119146a7bb9bf7c00070422126d6fb0f6bfc0515822a6477be820018370c7eceb77b6c0f,
  0x87300e2a17d9f7efa12882a1b38ab95bdb9812008810965cd6cf660b00484911194c9b41404022904ef68a4e25a0828972281f9550401078cbbd332bde5b480090333b35473debc1610621dca86b1dde636804181d81b2c76fb980303249a84b8de67ec13541a55432f08db95d7a0170018bb3af76f136e0524821bd2cedf16a46041565576e717372eaf000b8dc04770085f,
  0x1008d202555c3dddf0ac0442e88958e2de9f0b40008192eceaad15f8b404858b083bb73873df60900c80d98ca6b71bf7b2ad24084a142e3676faefa2991240a8a525c7befbde888714c141bef5b6b3e5fbf84104a229293d4a6fd84a6340983bb643bdbb9f2af60a2322ade991cf777c550286416ccb1de4dd5f61589a51bb0a977bdfe6c557a234281703327df79552ad121425dffa6d5fc0841f031a3476758edde2ab,
  0x9001fdc5934c75fb058400c158c687667dfdf8a808624ea86d8bbdd6f455c81502b5ceecceebb337e0b424825883c769fbdef11800b1920ddc34e76f8b5e8402965b65c9e9bc55d2e0155a3cdb6f73df7e2021088c5379973cdc15d6bbd67736f06e7fb7ffcf5dfdff74217b7a18b7afdf7d966c08a2892cee1b76adebbc29c080a82cac6e0edfddf86a0106a2321c18eb70db802455c0d5bac735bf058240cc1b2ddb195de0b,
  0xa06c958a5bf6792fe29fe3a1010df97bbefd7db1fb6c0251154ee254dd7855781010a5c3b436f75e2a800a48d24bab34bd3a1fd00924a28a26fb3f416dc400008d722d86dc0114499196ce6f959f00f052b80067debb1b6fbc376eb99fd56d90f6f67ea32e19a246ff1cb7ef72ad141582b982b517df7dec47d00a1b3751a5d67757bdf956f042043d6eec3b3bbae7f06008354cbe5bb3decf773dc13f922787ecdb4971ddfbcdabf,
  0x229080935a0b7bbe1d7a1a2165418ff41defc0980324954d5a77cc1203027250771e5efef9549020b436f32bdf63f7c6db689188adaabcbdee8cb56402a100df679b3b1b6d0181a740e6ec7b2abf052991809d5bb1e5aba0a716c35738d3af6fcad740a8e0aae6337d1b6f4e1871faff8f64eff7bf7cfbd7f7f104e435483736b9adb84d6800318d681d7bef09f7114f369fd76deff56aff2122648714e5b377e814,
  0x8106094556de27cf8b700a04a7a3e3d5d7b7df72aa021426c194dc9ebdf7e36d8840248e38dae71548fa70d6a786b5cbb7b7fe460a1030cb323befb9f8aa808a550192677d9f4aa1204af592db36bb5c29fe4a4095c4da7eff40f2026fe4c52f1b4eefbf7c02104b408e5ba79d7df0210847212b95d760b3c20a2728655b7cf7c12942a433467678c7e8600111511ac9a668abd8c501209b0dbb511,
  0x30010cfeb2df3def5f1b6f3d6c4a4ffb6cadf0840832089eadb62bdf0324060e4d503b57bbd1db7e1042d90744cfbeeebe96a80161741dd8762dee5b6f9808966925ef6ffe2554812da7ba149978b570c803542a1b7bfbe0d608d82a8969e77d5f7459882b102c36cedc6e7cad40159905b18e7a696dbd4c112eaa8dd9effb2ab1ab4605db432afce95f57910656de5aa3efae36d420546d8305eebb1e2dbb,
  0x1003378b5b2dbaecf79ffff0c00545612f11b1eebee55654712c16f65ff8ee380504a0d461ef266c625e0890470dae7dd5dbd81e20508b0dfcd5ee7bdf902058645c9bb9705d9f14082a1c2474e9eab09044185858545cf0160088ac068db4cf7c04028c1465b27667b6160811281583abdbf5c369c03c4d86c57b77a6f9ffe012040a4e26763bdb38db04a8542778d8ee5ebd2a8040222e637bdb6fdfcb6d,
  0x12092238d1ee5f67f7dc0820858f0fa5cc6fb9bfa020529b446635ef3bf46da4005b350b9ad7ff7c6db08c32159ba49d8f6fd2a865486a07bacdee8f91b6e0284bb0b77a92dc75655704d0d0286dd32b76f95500416c46e6b3d7377cb6d8801512d966f9ef7ae36dc080d0ee0b9967155b21f1c410f72baef5efd2ab80228acfb57bc946fdf0c04279074d5c9d9767860028c6e2366c1dad96dc95018ec5a1397df9f2d5,
  0x64020b11ef51bdea06dbe092033776c8b2ff7e36de702201de58dddef06db084850357773ed5bde81d049452971a38fd0080152ac4396976372da00985288dd274bee155800116496ddadb4bd3df1901082140c6b41f1360081312e69bd7b495b7811203555d9b18cef0eec0188cb7e66a5ccebb03040284773bbb437dcffd8089f169d17223aeedfbbf9544a02e8178646bb96da000110d36dbcf7f381,
  0x8a834dd2767bee4aae214812bd979936cde818060fdd12656b7fd7be36df8008028a7537ed6781fa21218359db1bf737f4010906a06d94fb65a5b6f0026502c317b6f6fcb6da870b8558d3aef767bf3ea912613997125aef7d78aaf92206442e5bdbae7d7ef8194a82dd5c5f76d9c7ff704f155d285694f4f5fbf2abc61028e6ac987bfd9efcad7e44eb2239ff3665b1b60ab204708b2bbcf955900d80cb5b6fb6fbe3f7c0,
  0x1510510f7686ee6fd810412c15cbb2bbb6c95400045486f199644e8901113505e36d71fbc6d881025c1bb968eeed4e557c00006b57e83dddfa8410881191ca4edb9a7655600b11b8aae329bb696d812104a315568bb7be36d0c503096869ef4e96db88211b1c3cb35bfcfd7b7f201098881918b66fbe5b6c2041384b499338b6c01122d247a674df70b68006895463774e3662a0c0487712773eeaf6f607,
  0x8a2204d4dceae1ddfe10cb440a76d9df82025225914afb569956d13014357138a7b3b3955cb4adfcf9ffda3d9de6f796fb7f003198e8e4333b5dc14101120e363bafb6de0a40063184759dced78144060915bb8dcdd6f96d60801b4c087baedaf053c509091ee76cbef0ed0a8322ad558b9e707790110400283b6f702800102c71ae1d3dc0b000128704e6e79f05044c21609a79679f05,
  0x26e62d91bb98fbd7bb038484d0dd7168773dddfbb03900aa826aec17777cfc1e3952da35a1657177b90fa04085abb37a0728a8520d4cd5bdedeee7fed76000090886bb3aa5cfe1400094086374c6d2def4088205b069636fdc244461a43792ee2d6624090a28661dcf3477c0bcf10a4fd55f56babc7eea4015004d9633b2c7df4968233836275b9cb757b9244b44580ca715af779f9243058148a29d5de655b,
  0x4fc34acb7755b37e7bbf2aef01cb04577751aaf0d7544b11783856c7cf6555204c909c2aa77b955089b2258f1d358ef2d5c5fa53dbfb4f7ff77c6f8fff77f042481322d9dbbb5dbfc05c097b7ec9d276d667f0f802906c9d7c31e3def04021622a66ecd1b777e29041944175d94dde774172891094cf56c716c026001b7933aeeb8b30118132a733673bbf2ad4028913135c97db9be35a40125426ecf375f026f,
  0x4d94a2a3dc6edeb89e0020c6003a73c8340242e84ab3113df7c200418420cdca75aa3c2000896c39f9ddd9cfbf1b48014542539b4f77cfd04288b0b6089135df78ab64201848cbceba3af88802408a87162b70954022a41ee63bdd7bbe36a0061798295d3dbe79c0023c25c4ec525ddfbdf2abc50d08446d17aed459d1928406f7b5acf3d7ac26042c4324e199d7112e5511d45b7932cdcfc55e,
  0x402406ac88bd78877b00a526137a6d974efb821080a88a2e59cfbf6fc4d004108c35bae3ab5c8900424467339b1777bdf86c008816856b8e376dcaba0000116cc8ceb76ee2b4001f0935741b9dfbff857e7ac1627576cf6d74bab80881c04d061dfbdf0a9020409b871d15dc28042402c3b38ebbb6c08436482151cf76ee0b0009a175a8bb1baef9fe0100209ae22c7bd76f029650c4ba36fc3beb5efbc3ee,
  0x38180403cdaf39ddf82808550416d38d6ccfdd05fd161197746f5fb3b57f9484545d07525b37bbf7d2eeb22592126b45fa1d7000229122e5be7835215310714b9ea5f95404041fec8db6d779df382d1d320d33a90d66e9f9f7ca02188a28f14b7779eef2a9aa6e915ba1dbb73b5714fc387eeadc0a9ed37bf80002430ecc89bda6f12c0b1a540c776765ef70a801085f735d53910500022ac356e38dd6f25d,
  0x3f7f46b7fdac77d5eeef7e76fdfbbdfe0425a28f25b5b6cf7e56bc222843458665ef60b76718cc0e5b2eeb77e0610eb95c2b95966e79af3e00128c189dcfcf3e130e0160c0a4de9f86a800d2ae2493addf04dd2611a62a5d8e6f6f8da460852aae9b67db77685c3c8c5adcadab7b6dce8f6ae0041545af35966f6fe28c00ab1880dedc2ef95af1a5cb568433d767a15ac70f099635a6ed3d5d3f5dec40299940ad9bc7780,
  0xb440b94e27337cfc270410b64629b9200584014bb6cd2d70b364050730b5f11e12ee89c19ebd9eeeb7ef7d3f03e00c030e5b979dcf3bfc6cd84461f3dcef37b7b39de100482c36b9946eedf5f95d1011310b654e2e04c208446978b2faf6e96d622409b728b645984c102c02a749ecf399569528312decad89f7ed2d40501105995475f876b852115255df0cff18440381167b64edfcaa,
  0x99954a0f37a24bebf876e000c1e5350cdbdd516c005b0612273c757cab4703a50bf4db96d8dea08561049932f73bcaaaa0086d2ccdde44049b2c49ce8cf5dc2f1900049c53355efa29a2382cb7204f74bd7a56b02c2062e789bbbdbee24104525871c49dbaf41aa243242dd796e3608084006ed31bdbcdcb6dc20306154e761f2b5811344c13b274ad4ab728988837591d95eb,
  0x24858c6f230b77cb6d230053718fddb1cb9fff954180041cf1b4efc6c5202091454e9a87dcefc300210c3865d6eadbf04c010c90293a9eade136428ca8149d4f2de130341595759cd79a6bff2bfe10889c5ddca716feefb96a0040a0a0dd6bcdf7e5b6b420530ddb49babae7d2bf5041119556c3f4557848a48c8eee3bdaebef7f89008914039597f74fe0004000c58cd9edee09d0010ae88add7cf7be7d3,
  0x200e414d8f536bd9080881088d67766e2db42508a905b9e7727cefb888041344b06659efe56a10203209d967777d2daf0a4b8d8368eb785b029646c05d93933b2ab6213521cf4dd2d5c2c48080370adbeab229c02300027b27a7cad6100836b8c2aaeede1b7f209014e57aed77255bc1120846bcb45cdbe5b68c080064bbb47cee439a4a2528b94d56db39b7ad12424e54e35477ca47e,
  0x3400c98e06d6ddcc29a9426827159b69ee8a42220038a654f6efb84e1110a5c66bd4babff77caa022850982e3ddafc5b6e422bb05369aecf2fe55689a6168131e4bd2d54022217b9b579eec1dd404121bcb755dee75ad00823646e9c1ef7bc13a086b1467755ef5f836011020b56369de3df1288021373edc63670940030d3102f3af6099000b61366bb60a3f040003162b5ab9d16f90,
  0x129578851adcbede81204288216b3ab9f40c0111294a91b2f1df78f942018c2b25e39ee716db00a12895c8bcf7bbb95ac0025426bb5aee6dcef8141020c3061d637a6130d83599ba29327772ab8086868b95cb59be2d0b02342706dbb7426e1a0ca266ecdb99bdf13a85883817a6d71cf049080211abb33c6edbe82b00130c696eaf765359c65040921b8ab9723db3ef9000805c46c7a5ddbbc0,
  0x8a20fb0ab1ef59ebe29e1857e965acad8dc7f120210c02456f6953bf712802403035d9eb635d912f0206412c8e95dbdbf136048081ab6f36ccd37c270120a64117cdb7e56d802861051ba2e6f7955001c5ea5b1c16b72f1540102716e36576766de0500402123ae3a6bdb0b6c080d0a37a4deba37d96a02424ac2d7866e3d4b6d004082143679c955220806a1caad36e01c022c025375d887bf7e25,
  0x40c001102be7e82802063021d34d7df894284000a8b3bdefbf0582cf104031af2a9088b582d16ce7763d0de9c0405165c49c26ec3a1c5eb987839e2a809a020206dd8e69a601506e244e68ee53a0aa2341c99ceeb85b00412e8a48ee3e8b6da8d01ab80eae366e29f350c64a9bcdb03f8a705a98d0952aeed0d64a341805d3afce7e5b76ccc5d4573796b688d3,
  0x2a89a9653cf5f7ddf06085122c0b9b23777d4aaa8905de9d94e777c156d022c722dc9a1ddef2adeb0702f3e7b9dc5bdc1eaf7ddce55388daa66cf62ab0b184ad8a5a5ee0837c9318638ade4731d89ef21012a367736ece7d82c1650d090e7bb377db8a4a99055ce1ca66fbc7e55ba28b20774a6e2bf84130103a26e4b73f9dfa290183948e58f7e35eefb8b581032056c59badf641ad10c1cb7f697a23b6cb6b,
  0x3a0a016d977475b3edafe222016004766e3b6f72af41080d0a4b71b6d2ae8024506e26d45bbb7bf128511204a3deb778df3e1d00001c70e3b60f60a00110821572dadeef214041047eeaccd77773df0ac69156915029b7bbf37e0c002133257b9369db3f957490012b0afc975f3bef7098921336977acb477df6555083c1732ac5fbffbffc6a82442691b151cffdbf06f8c06100b9cecfb6df60694183a73d66dcf3afbe0b,
  0x40094522b7beabe7db8960844188c75e56b9ef8298f804914eb6dcbe60a094622dd749beebdf02c01c986d7bdaddf9dbaf818d1d0d39a6d1aedb82aec0801298d2d736dfa1b22416151b2e27b4f70ac10a92c14bb89bd9be32c186060879cfbeefb118c20167cdd4b59c7e55eec42820b97ad47578884050a2332d92df77a15008424b5cb25c6d70a582bd0aae8dd4d7db40c000aa529292eee9d7911,
  0x80100e397ec357bddc2b808a8411655ddef761b614046a6ca28da6fbde1ac2804690cdb1b7b97f81b1016b927949c6bf0320589889ae96373bd2af451a70a91bc52bd9fbc55ec0014293a6d69d1de8560421414d38ddd1bdc1544834266d8f06ba5b5e09096a167033d79550106075751b1aef7b712c0002a634e55cde7829140442a372e6edbf3bf8b4006332d257aadd4f59fc00804135bab81bcf77d0eb,
  0x1e9d75466fd82ee6d409842498b5d4e4fd6459c850c0329b8f66fa2b331109036b65b602bae1410729badf0fd1a7e8264605b3db6e3fab70f5020821a2119ddd0b01c448a5d2c9c77bbc832000c4cdcda967a7df7856000c44ea8f413ddbd1578c42835c56a45d7df70db4c10b3371d9b1b5871b6c02683d34cc9b77df5fbf15408084ab36b3bfaedc7294840055de3476bbdcab6604c3411db6caf3bbbf81,
  0x80c858a8d9f836f081a504a5b6e3bcf655b6000e0e72b96a3f14c00c66cd441772f4b6dee29912e33e6ee9f7a3f8acc125186096ad97ba7e0410a5f0a43b57bb37e05410014ac34dec1acf378931866de5ededf78300214561839dfb6fb45ae0424852ea130dbfe89855b750b79f05a8c09f090dcd5d7bbe7f15468de659e76e5cea9d5ba19b72863fa8cc7bffbf7f2aa30e9a8974bee5eef7fd02,
  0xc808b5d54b35d47b86de201640395d3ddd0a1022690e8ab1dee96db006c584af49d7979f2daf6100c674d9dba7dd8de8f220a4c6e56e7bebe0d425ccc12d33476fbefa575aad30c1b38f4eeea3f2b5c08132e113b39ee5df0088d222e287173dc5f88e8463a6da21bbceed79dc0e00c6847253b5ba15ab12215cd1d2af6e7b3f801122819875db36fcb6ec08346140b4f9abe5b762aa097cbfd4d3dd9b84,
  0x9100bb5cf59b0eeddbd178f802132a362e75cfa37e234886c8135cb6f5ccde2cd120b0c5df73337b3f770980615093a8ebaebcbc240114113d2e3bdb396db10a44f35b2e9f4f62db6120b22db6a9547bbe1b70008b09976a7b2f8a62221908886e57e5b6f88891b154df69777ddf020480a0e0d0ec77afbef038243b945735b9cf8e0301030a08ba64f22ad6160603116379edddc1020234155bb1f3defa5b5,
  0x80804933cadcfb7f03712118aba5ad63f965bae006004ae6e3dd6777642188b522dcb08f5ee1b41e1432da8dd95ee7a00001a117836ddbb16d7222835c51ab1af7de716c548214c5c77e71c5402007175b6368ad5f2ab40a31d63ead27bf3c36e04106ecbaa1cdbcfbf19408a1368dd9ed6bb7bb380c1146c056aed1cbf5f88c24a39605db39b5d60763254137b4ade775dfbe57d54640f1af4ed8ea9ef2ab,
  0x46210a670d5edecb5bc0406a0ded0d7d2f16dfca811830f2d2f7efb38b6c020d06288bab34f40c14422c48b763beef9f03002611c6b0762edce230402064a5e6d4ef7845002c1069bdb03e70588c4aaad294aee1da0a00411974d13dd288f80911448d8b3f3d846245120d4bb53b9f71033058be19d41353dbf7f00858481d9198f5df00c0418134dccba2ed82002080b692bcfce43,
  0x401b41b95a59acb5b8110d04b1739b3baf57bf21010a2d0d2cc6b64b95580442d85b566bdaa740c01073436daeb2e5d788e706f92acca78e5a557a140236a3ad14ef78101ce4e82d6db55bef79e8a6809865d01a36e4efc0c1022610a97bb553ee13e9102ca5fb39afedfbd2dbf50002b13acfbaef6905007d031b918fdf79f15a024045b16c72fc26f421046978b1b7df22a0c0000de1d7120d,
  0x2060123b958b3ef4aac41905ac644ed6ef89b81100cacbaa3595c0d01292a863a7b4e172db700910c49bcdf345b6c002b114276770ddeeec4604002dc65dd6e67bb796a820201165571b8dd6a50000062a8dc3baf9b110085869696d578f6381808116463935dbbdd606200b606a696637ae55700405b099b5abace8180927f16ce560e7500817887a2d9bbef3f7a0008122db645bb76f796db,
  0x20891d9a5b363973ae35a020005933a579dfbe04021104cd6e2e6ef3a2200892c0d5b754fbd018000853ae9ab73b80300021829d6334ebbcdf7908008956c1ec6d6deec4d4083016d98353debe554006a83256416bef5f7e2d42011a259eeedc6f77bb8808463720ed963dbbdb8a600c46c42eb4ccbf5c0e0400225af2d93c7b84f8123154dbaee0cf456d8062311cc3adb35f2b6c105007125c7bbbe8adb,
  0x2978a1afbfeed5ffebcfdfdfdbd2a9a9898e34bb79e5b58008829a33737af9fbe1a800518298ecc6debc4db0011616b8e8def77df956c0200899b399dda7efc2c008596e8af6363bbbbd956c351c93e34ae6a1ebf019092616886ad86befa064082b08da5cee2edf0a286469936677b732e95ae000501ce620fadf137c11309df59b691eb8368b06fa6b7dba8cdfebfad48e84b90b22cbdeeedbe5578095595318681e5adf,
  0x1880a235f5f3faf3604021682d1423d3befc3680a158938da5a787df7a45800490a0d2373b78281206255977388defbc1600d29e26cebab676bf63284c03390ef3b7eef7b655d010014c97363beedfc2c92281aa58f66efdf9c35802105a21eb64be9f0ac011120e4e39bdf77c2b1a202ee09d49db77d7e07120a35d0775a4f7879576022a88dc34ae66edf8aca88c824bb8ea34fff0750c438367bcb6b777d90af,
  0x50826cb99736aef7ccfbf02d6630c46ef2dbbd7fdbcff568084b7ab0f2145541042524cf71a5eef85042221569b263bafb15f50a45345b6b32bf77febf95ad7e411f9bb96d566ffdbfa930a0812e164776783f6e041c9b631963ddb7def38402b2b02deb19cef6b7caac62258723d4d76f47ba575851353435a695968b528a855db5a778ecf72b7f6ee7ffcf95be63dbbd6fbfa9bee7f0e64a0ce9accf1e13b09102349ae2d3bdc4d,
  0x8a0115b6930deb52ab03104ec4c9bcf3bf5f02010006a6e9c7ddfbf11110213692bb59ddf6f3de040a01896e99b1d5d65560041c2939bad375b6230042a0a6b9d3b457830830304bacc8eed7bf2aa0054084c51af9a0c8a103249ba93796d3f2b59213074ad24b6cebef2ab0041488d496a3dd6f8501108849baa5eded0db81031106cddb57bd87e04646853a2ebdbacd79e703042e185b56359efb6df2ab,
  0x25052b70b33cbc26ec295d6117176edfcf793f009014d3f5b12ecf6de2b6080ad31a6e4bcdcf7c29e98a1741059cecfbaf7b8bf9c0013436a70da3f5fb0981c83734b23dcfb5e0d000a441a1b6cefac1220866881969d1810000288dbbcedaf973bc4430984b2d73569df3d0980281952acb1e6bdfbdc0c211889a4663bef379e400006b24dd49d9d6ce57580244650cef27b9ef864084657426d975aeb79ef03,
  0xd880241987d05510012611a50be1ca00261415ddceeb372ddeb0808b04dc5df79e45a8c0009c6a8ecf7e15e8091560ab575585a04088c474a2f66e82e000218a74f63b97b05a21a20116ed71df5db6ee0e000e1284479f4ce23101ed94857e5de3ebbc180050c49d23325dbf00004c634c9dcd4d3d957801118a8e4596b7cfbc3590494c109c7db71b6800661352719767d7a29,
  0x44301124e69eddf11940620872ce6b7cefef05fa508334a24e5dd5d3f88892c38ac0dced77c0980c25ca0cc4eda7362f2320103b7036f5b3a25e00a82d89d0cb9efc8a801458133d1d5b2d2ad8212020954dedeedfc5284305adae8b77b7178db604261411dd9b2aef7d2204528391ab661daf5f7c8d1d43122dceaa6af311ca4a4b312cd4cef00a1080681b46bbb7b5f0161402d1c7a32bf873,
  0x7525b426f4d9db77859c01074136cf6776f42e9403723f6eed4a71828ec60670d05bdbcec200284203255a7702f25163424775521684422244a193eb7cb6b610d947027668f11b5e1018c594e758ebb020220a312a2b3bdb2df744400064ec48f789a2d2105a53ae5b17e1bb80198c58298cf2f816001c24d82575dcef02fe3034b8c6719f37df0598c83430a6ba573ca1,
  0x28c44ac35ecc9cf77455ea05c18fce7b7ef5fdf7b05803d14a69d66dcec7de83664c641ce6b7b8f793e170b9ca62b82f7586fc73a20185a24953be7ef71100284589b29af612f7068040204ddc1dcbb2b7b1084585956b4b737ef8280508da283b770d7a7c0a80514b2ce892eee8b7628aa2a3422e6d5faf8da801581a236dd4cf6c5780410414c9dd6e94b5ef84069a151b8e5bde2ba241c1f451375ffef62bb,
  0x104894941bc6f73f7c6ad638854a5cd47befbde8a42850aab55fc5eb33df8b4e00491499aa4b2fbd12aaad0c16ef2eedb9f855dda054565722dcf5a2ac0414c196cd5335afb0a83baa83b2f2b570f7caa1c04509ae3130f7de554634816297b71d7fefc0b4c3184d8dde9db5ec30be20061660dedbac8785e094e1e3f29cbdd7785b484456090d5eb7ee03105fcac71362b7af7ebdf2ff7f0dc05bb36c3756f79ec6db,
  0x482acc5b8a1a3bb3dcf04c40023db2a36336f7f7e2a024f036c7e37f5efde9c2a80c240a765d8dabbdd1f82f80c2c5d8886e69f77e119142c898363b5edcebe2d56014a99abb57a70ab122c0b6d08bd76d7de7f11f00248a68cb35679c0bf885931162947bbd9efe60a8a01ad2d1b675df3fddc522226ad6653ceddac5fdf2a80890068bb22b457f1680830cc28cdec7b9de82e008a108dc7a6e3b9d120604a82b0f1b6bebf956,
  0x820bf71aeae35f5fdef8181004d8b1747ad8abae180dc1c9b5e705b5005c2a86deb577627be59202322306cf4e2db6304a0ac125abd113700011649b5a771ef3bc3d600030c5826d9d5c78a210036952aa773ed5781800170c816e79dfbe548c820611ada6f716be842852b5da91701894042b88aacf4796df881111945874c772d4f0a6534b2d98b7d1558001625dd78bbe7fbde60fb,
  0x63b5fb4f997335cf1fdd9df7e00680b90ab1b7aee2af501844dc8bad5daeb8f2a80000845e34ee5df6782884202897d5b7bebc0819496ae899bb7abef957640801dadb45ece77bdc5ada891689775e647b5f7e0f7800288a6b856dacfbde0546868377fb86773be76c108019a1192f4ee014e94050765d4d2bd6fbef7955e400c2b9832d2da154411269ac0bdf6fb8b76e31db76d00bfb9ddfb93f98199a84e4d39277b955,
  0x300b1f2744d43dde9550d2295682b5bc79be5aa40245c165c73bbe1dd838703690b34eba5f78130282403758efbe97c0444240b2b744c73ddf680f18caa1436c9b73dc456a004ac303361bcf876680368b2c179eb7aee98361a2da88bb466dcf773b04e28b9abe66deffab7adffdfe0221a842eac15b71ee2aa944918387763ddecb6b00024091a6a6f6bc040018c1540e3adde82b485154165b26a6f8827,
  0x2fc1a0db4d26e76f8aaf2a3debc5daac7b2c5f955de42294760db0f5fbcaaa021490e77995dbb7c078510ca8acc43bbb2abfaac459bbd7bedd6e3eb202044c49cd25db9955f1083152bb65eabe509d60448140d4b7c2400084925dcd875af2aa54845980dca7767a7c52803108f51ad5c77caae002d01caea8a0dbdffc0c60b425dceb6ceec3ceefdfc065d0ce572ef8dbb8cbeaede2d258e5ad0bef80a,
  0x170afbb1b93eefbf7a77df17fc2005d82c585bdedf78b57bd47a856213eb9bef2ab832c8c64adcc4bd20c278241b70d3beb6fbf8b3415416a6b5b7fb768e8b3082a1616166a2eefdcad62081b79a8aeef7fdedf2eaf18a27342bb739e3f7d06e429a165957933c5dea0420c54b0e4e556fc36e00507d8d4deeaede22b04ac9062eb31da3b09c80c188c8efebeadfbcaac21e89b06ac7af6ebdef1b688a05c49c636d60aaf,
  0x1921985bb4b9cd512d5c5050250507bde43f04f121348c53a3b727bdf5894418cb4970ad7adb03e58815a3cde675d6fe03c60a9011b456fcfbc1b6901498515a4f5e3b41d0042228db625db9ce4010100c32ced96df1650c0169fcdb771def19c92d28082cbeedf716a119185ccf58ed4f8dd8203456243699d77bd1b6db09e3636e8cdeef7df7e100c94501ddcf6f568db7a2a101dd36aab44aaf,
  0x14ad0515a3353dd3bf7f002809dab60bb9673ec6db68a190586266bbbf7e557c04a04b44f18eccfc0ed000550acb50767829828e092db09947bbc2c80180acd22a5ddf30402814a392ccd8d997ff5fb01bcfbbb345d3556fb37df921e0d66495a59766fcf60660830221f1ef24bf6180445241a76a73daba786229932a1da685fbd7d2a8a429b511bb75779fb4698207b036cd16b1df955ef19863af5f37f7f5b6ffffefeffa,
  0x803220cf328bdfc1d1f14281a774b9dbcfab7e808362e62b01bdebbcb6b0450340a2caeb1f2abd0800588de51b5f7e0e12506cd12d059b4b5ec0202c240d53734f6f11024b202c88efb9fe818248840771be3bee7fd021015200cd657bd7c6da0884b2f9adf1e737e02f4c2369ba9dba9f3ac95409010bb77313776dbf7e557c8205236f39bdaeeef5e2b5a040998992e975f629fa0d88ba7637ec9bf3459,
  0x1407c2c9363efdcbe8188284ac508fbf77b9746db88262cfad5f1efdcdf80bc401c19e73a9dbbf4e56a840597e1e4a7fbe9f95510130469ba72b3bdc7010f4052bbeeed27ffb7f7cffdffec01062945cc7ad8dd0cc101349a9462efb6ed2aa2480e82ea36e4b9bcaebc901416f1dc5e30db7a854eedecd26e37e3f62000335cf51ae77b7c7848102418d369ba37be3e0880144d61a4ddff60f8201b406fab9e79f82,
  0x5413b2d8cbfed9c603ca0e8dea8ec5a68fef46da800ae4177b60fd8db40184c894adcdbbdc95a000c4d12ca3bcdef3c1b0a284b429ec6576937df84f86212999058fedbf775f4aa0154051895ed176bf1b6fc000582e2fb6a096dbc00054d9926a6e3742900005c1617ad9ddb2dae8269158d2e3c2efbddf08812044a870ceb66cc540450340a2caeb1f2abc003062265b347be7bc7960182599876c9b495,
  0x20028d2c5d17afcfc6d400453a33407bdef157612120a63bb9c6dfb513a900515b73469d9ee9bf8180b2854ef17b5fbbaf8840030324bb67a5bb96f7706c284dc073b5b5896888285555b80af71ad808841fc8ee3bbb6b8b9e45e92463dd933da2d600ee52a805cc1bbf0044509d1477dcdfb001412597959c79cdf8090014944ba66a7ba5a060e54357b950dddedda36d0030d70990c6db2df2ab,
  0x808360b726ef9db2db79f00b5926ef5977bce8a6040c86e356137de77cabdf03048069d0defbad1b7b0320411d8b379096aa8acc5a98d18ed655a1410b14eaa49b7bded14c0216c83652a6bbbac53000126c46f34c1e85a8510dc2db6add6586b028194294b8285042511a175873a5c594118c50041a575f96d70082623edbbdc879ef7c080ab609b766a50af76e36b8811254cdbab377ef229,
  0x2002c45aed8de56e7e248b01254ee98a3c0b0101b18d746e7812000225536d767501022c05b4a78575db048bd1a9033369ece80bc001b1668e4cfb9dbdf15a420619956aceb7e9a15f1dfa2abb336e5d525ff5c0008b1835a6e9e5e317e6815a962e443bae1658102054244b7dd7df09701d7ea5ac5b89fee2f504e02c85e8c39fc5404213705136ceef96dbc91213682ed43ddb7e36b,
  0x8d0a06f2bd577c94b69d1850c76d5d79b7dbcab8924a18186db4dfa558d6604e1661a7a0f9bfe47c0b63841e3caa8280515b4e68ed9b69c121816c5b95a1bd9dfbbcf05e96cbff9fefa3dffdffbe5ef6faf7ddfd105106526edaa5bbf888304858d8ddcef3fffe2d42614538d4b5da6be953f90631b9ea34ec7ddbefaeda550ecb4b272774fbdf74ba002124341d6d99ddc220000662d2ed54d7de04048419dac5977cf7f02,
  0x1818827e56c3eeec7b3f2a910605536e4a8af540d11a333bb0fed73826f1020ca0d93256dcf16f02040a82dd1d05e7e13439948cab1325b12508a452c9875e6db09a01b1ab5a4726be55485001caec0f7fef9f7c103140b2157675f5ef86d6082093729497bf7afc6d7e118348b24ba5ef5ef1569062f050ac56cfafcaa4c84c1adea7ff3de7cfd2abc015a3eec69beefb77fc37d648440461ddcf7956,
  0x7f2024a9dcbc4b95ab024641b3a71353f1a7b4d4f862afc4977cfe82102b142b6547bb6d19d871066897dd65b7b71ff6f8a460e11cf2ee6097ca44299d6e6749d7bf0998264415addedd25560bcd3263dc576dab840084c05b4799872ee088000c91a5debddb7e26f104482cc8d3dedeb7c368004922cc994eb9bb0d780802a43841bac15f0032485066f47aefe556c498844ad734caa,
  0xc480d46b9ecbd9edfb8aef0a5b14217a7631f15d1804488c15778f86d9208243763dd9df2c53c04aa44b26ae54bdf41bc021866260d93bdaf956f10408c4ce57aefc7c8a7f77adad7ffbeed6ceb3b5f2ef3f804303139cb5ef3afc1d8100c44e8a5d7b9fe1003308ea5723db6f9afe3678212808de615b7b703660870500cd373a773f95500f0c0543bcdee6d9540848031799a5efbcf955e808c07145ef5dd63cb6b,
  0xc0d12bb27aebb3c57e86010b9cfe25f7ebe1b581c0405159b7c5f8aaac464c56b61c6cbf7e2aa424a191749ccbd6bf795d774db4a5635bf33ba7fbfef88552c116d25fd16ec0881225b66c76c96bdc51768436d7e9733f07644c030ad9d25757e36dc221823ce9ab58f7e55bc94b54a998f3cfd7229c1220a149bc87b45b70a142a063beba63c54050c203b790dbdcfbcaaf60964b954cda27c08f,
  0x14a096076b6f1f677f164111460e61d1a7b79f1363190406a18d36fcb6d04511198c3a5d3dcf0ed88052280b33ebbdee90cd04290c2ec83bc73d810102cc67db68b8eef42a809440ce35a4f77cdf9020024206c99e4e2bd18891732275ae9cbf13d084060a96c712afe0a30025454f37d68c1b304802e0a8bb4db716da00860447ba45de778a4610c10b37a979bddce0900a891b8dd13b9dcedde36b,
  0x18101a86a3caef0940058848d8ed3deeb89e074922964b765dacf515d0c20028d1b77a6fa3132205c5a76177658b6de089a022d9ccc5d3bb11141005baab2f18ad780121419af7759ee98b781220612093b5de2dbb24406e8b398d5ef3636de0001865bcc9bdf73be575ee0816c904d5df71c59f8114962c8d72cdeaf7c4f203902d87a1d7716d02400d6998ba63fbb89a01588da05e3a95d15e,
  0x51294f1cbb3b3bef82c246601b84835eeef781c00361d6a76eaaf5eee037521d05945d31ecfcba90840b52e4cadece9c93f0104548d78edceec1020c0a228bec775ecb6d0001885b64e1e3bc5944428c77376cde6f7738240400ada25ceeeddf4aeb080640e328d2eafc55581258ca5fb4b1fea7efe5a810b101286f0f9bd2b5fc154c125c84e4abeedaac9e32ec6baf65d09e044805b171596c7df05,
  0x100e25a999bdbe141895014898dfaf6fc290002a23597305bdf7e0e05d934381af7dbd316d8150c8854373daedefe5aa10051682aeecefbd7ae2dba00042b61973a5f05b60900d066e5a53ddb77e5d50059420a1709edf2d5e04458188d1a9ef74178408121b6358ea7742408924e4a765b689f96daf232009c64ebdaf7e5b7a0080639af33b6efbd96d61022150bb9a3dd762d080c9aa475e4d2404f,
  0x4948c538ced1be7de0500a3160ad7ef25ded62b6134ec5a5198dedcf3f1ab40dd564ae0fbaedf06b7064bd2658633296ae5c2f2776c18e7372d6fa906528ac21dbddfe3000420c8af2ad077e8400500631663aefa789532002cb5e9d1b4da89002844a5219f63034008219ab865576e09401400484f4ddb6fe5560201306ab7338df572d50412d2c6d5d561d5dbd82800a342d856ba73ddba0b,
  0x42150189c5decedee82442425406eadce04a820091f33d3f38f82f419200518c1ccfd9490c8204cd346baf6b9fc52001b16b2dfa3b3fad836020cc69c2537343f60b02fa0046d1d6ded60d81422157136ecdcdf6705c0915346b50d56e9efbc186de96c52e56e29bb7df8d780010613ab4e559f77c4a04032836ddd836ef6f894410c1136edeb379dbc140b509a04de5b6dfbc2a04502944b4c74f9cdf07d,
  0x2882b6185bedc57e2d8101c26a8699ddad79f8db60c2c55241c671f6e25e100cd1594c6677bcef455e185412694b6f73df5a2a410544a3d2b07af7e15980449a52577d4efb786be0e0a0fba653b9d36bef8cd04aaeef52ccebcfdbf71f77c000875fd6ec76e3a85601442c14d949def8fdd0a6a1224d0753d658cad351d3acf7eef553fd76f7dfd7df6fd2064a11b1e4d72596d6d0fe78ebb3f5b3fd3e77e7ffbf800301918bba5f3782,
  0xbc08846544b1b6fbf1371892529a74b3ef6df0d64a1439b0359d9f5f95a180c8a494595c7275944060b476dbaee5fcad01814b2faed9a3bededf652001012d22073770400066cb5c1b93dbafd0d4028a029d71196f6f42b083b0e0ab29e7a2daea645a487696357bceb87dec246126aadeaa3bf770504a00745776bc9fcaa0104180261e59edf2940890333396523f16b4000a84d2ae361b3df8ab,
  0x288018ea9a3dde7d0e4206a6280d9b3bdec5b400206615cc372d10802485a69ac8bdd7a158494281da6a5aee7bf96d0006232633557a06f7e08282064a7b9eeeafe5a878e4e05b27b7bfbd7b65bdd0044842a7b1b69bda554040482ad67267b9e5dd04821664371a557f6ffdeeb2ad826301b2dd66d8cf7bdd090237146593358e5cfdfc245c231676f4ddb9dee7ef2ff30204a334a486dcd7e84b021a2c8ee2936deebede46,
  0x140a2b62a95af97ddf3f17f50011168462b4d6e0de0208a5339d558bb28202808eea90d3df33f89010293eef5bb1bd77bbefe3ea802837e9a64f0d5ee2bc04002b98b634f4f789b88012d9adacb730059184625acb1e9bb3cfb876e402c9205b93397cbf0c01283113d64bc7bf3e230086b306d8d7663f5f094450c49b6f9cf08aac0109251d71837dedf42a1404494a1cebb9b0b41041245986e77bd7955,
  0x60602296cf8aef3b848810aa04ec1bcebbed2ab0c32148e15cb73f5f09000988a2cc2b2de168010303699d5b91e8280010862d2f6e37109ec95141b9b2e7af7c322221201d14ddd76ea15a194264576b7447e5fbf82025316972a9e5df79f7a22402e81b50593e8c18890e05bf51ceef737dfc0012a825d553e5bde7dd8030151bc44b3ed8f7cfdf9550410fd7e25cdf7bb5f71b6814818e346666eef57f0c,
  0xa00041db339bbfb8101cb123385ef395f09b892b9cb2655db79fc56000055cc72b77779efbc4d1206626e44ccab8f7c0df020191617592ee7dec13020089a7819dd7df418021286a36c7b3753c14009181b69843bbbee0802809c16ec5b67a655408854d05b528df3bb91570430089665e5bf7f7ef000a1304244defefd4aea0012096ae3166eaefe0a9a0126ea30d6f5bbefc1040c00ddac8ec7ddc33,
  0x134540811bafbbe854000033717b917b6e12007522c336d33e7795aa08d240d9b734b3bb955437a56d9b4ba93fff7dbe7fd5dfae73fcd7fbe3ff8ffd7fe5ffdfc10974b16ded48ee75e5adfe12061a2471dbae7e0d6e029624d590a9cf61ade8325498da4973edef2d6ff1b8ead28e1dea6ecad70132554d152b747f95d60124122dccbd473ea23c301869bac34bdf79f78089122153262f8fbdf82afc004c2ca5894776ac0,
  0x4651310b0377c696db58770aa65c3adead8605408a0b3364de66030e14465d9736a6bb614016891605a5efbb96d6a7089764d595df60b6bdffb46ea132e15e779eaafdfbfc1406a11db47bacb6a0001422dae43776f0b8004143c83d9b7cb5a8002387196739f2d6fea6e24bbbb705e2fbeffeae9422492f8ed8dba9bcf9bebfbc952042e6f6cb59bc36a001914e3a378ddbf78960401961336ad4bb6f05,
  0x81ae636c79ef6770db8094260a852ce79a220a28135d68d9c6afa0dc088412b392dcef6d72b5840065a8483dcbdfbe1b40040899aae619d3e1ee084628b72e4dd4bf7c2d7457908d04f17de8ed40204510cb2bed7b7c36e00005b64591f6ebd0a1010457266db8ec0a71b6ac17d9aeda6effbe55604100896c15e5f0bc60da550318c779ee95fae8b915c7bb6423bb595ac850d299991b5652ba,
  0x191e64ceb635b63e8daf08aaaa8869b0dbe4dd0905880d73553f93774a91cda48dac97cf78810042962e64cf566078002c2995316e68f8720410933762e875ef78340421118728d6acf04040c1413875dd9efb06828693ce5d3aac5bd41400211298c27d9ede0dc000a88d64e7716edf8200050d1d3cdd4edeb12816c8aa21c5b5eed86d020463614a6cdf10280828a4e373aa3d7482,
  0x40ac15d0b8beeaee13ec220020c7b97bebd57e0e600804490ab6b89ec281281a52a718a00421b00cee9b2f912453a42855ed71143dd9ffcbb326cef7effe9efaeefe00014a6ad1a1777b77e298024109364dd66ef8f0980c511b188b3a6dd391e0108095b945bbdeec1b67e5ab6645afdbb3a337010aafad4169b6778b6825a119ace666eef95d72000a62cd8e67696dd106aaad0211def7bee2a,
  0x120890d996d305000845825c92bbeeea2a023592b09eb96f58de8ae667e1b442ad2f1bf790bc483a2e5065bedf953f8892642dce8eddadc88708421997648dddbeeec084a4d016694699eafe00448560ec076bb38ef167fd1a851a393650c94f78005310e0a1b98f0ce02d110610b7ddcf7de19808a200c4ee77be81740a8b2dc8ba76ed775848142aab4b8d78974ec0100c79860af2f6de5b3,
  0xa2828a49efffb3e7f09aad43a832d7bd83b809834458c9fdb9bbcb9fdf0220409a91967df9ffd17318a242e516f69ae2c5eb0003221da46b7ed6896800169197b555ceb814080c05a19938fdf873885150c2b2ef37c4f14aa109e3b473b4573df17ad9c0008858bdef07b6001095686b56a6ceae860110520c8ce6eb7dee23e4001c346b93d3ba627d802206b012a7778c1400a08456cdb9cebbf875,
  0x88400aedb07a75df617b9954c801ac75b3ef5e8aa810028491dab9f3e60a00a041513651fbf50500c851a46d6dd3c7ebb050020408aa76665bc1e80040c42d66534f88810116490cb3b6bcef1880110061d64d37af11a8c0c61158ee1ebe238021862c6f53bbc6f709db84856d4aa926ddebe550024f700ca1b9ce7a4808c19ac372dcdbefbde16408609ad4c563b741dfdd1005b0b7ef86dbefbe36b,
  0x358a801cccd6f61cfdf0762ca8ed0f6feec777455d82083528cadd352dfc6dde14b84d6966eba2fcfb1b5f80612d0674deeefdcf898004229877558d7df702b01b155c33af575babc10c4cf16f5d35bbcdbbbf583f84831a422159bd3b5f41dc0240698cccbbbdb71740101602b545b9d9c1d00a0112ac66ce7d7834001a076e4d569a35e2df408251170c2f4dbebc4f600a8c12d6b42ef1ec1a08511a6e574d571fae25,
  0x1389ef30bcecfd5f7ff0e13181a9ac3aeddd742abc1181a0169b02abc8210f905b7779ee2ddb312a1db60733b33d2a83412446255cebcf96b402990a72edb7e3df7efbf83c129b009dcf62ee6f15eb01e42697bf7ebbbdbff783f8004b19739147bdce7c1b0406aa2572cf6acedcec17000bd9e741769dd7f7ff2bffb80a08092b359dafc1428616b0b6ca8beede55d800225dd99d9b127bbf15a014d2d3a1dd19b5d6fa29,
  0x3a3437d6db7ff736f94f37f7efdff81198431b60e3fb2a845416d09a9a63f8b501b615db2cbad7de65bf03821025ab4a58cf67bdf01d906ec25a7567f77a9fb6fbfc060c8cadba5b2d6c230ab4f2767671e7a91ad15d61122daf18555006a0ae35d5b1b7aef8ab802681db4a939edcf76dfc260002513920bb9bed7c5a02be2529baa672ed7e607101824dac1a1dbe612002116518d77dcdebc0a602816b470deeb3a82,
  0x282c3890cc6eb9c5502360690d92ae6adc557085319030d9f673e2aa061071b0933dfb3d2db600900e86dd29bdededf89bcc1aa8fd7f59e1cbe821d214cc6d5db57ddd6f92fdf900032e28326f01d85094c20996b625b70004204f521b6f06014500052ddc5e6fe100080b8d325d1eed8abefbc3824d8af45a7d67e0aa0547a02c6ddddf153f00841113366cbbd72ab945d0d867a3395eedf36de,
  0x120a9b088674acd8362388338d96e53bfffe2ff1c6b0b92d9deceef5defb8204832bfcd01afbbbe2ce682c2a8ec97fd3c7e0b345616831b5937afafdfcad080c241525d1af4b6de2001954599978dbbf96a041449a8b715f63efdfc268c62adc3b8b6ecaf3fbe5504084a621eb61bc955fcac35f3ee977e5f8fe7bf80013483740f56061462564b6cd6afe4bf155fc24a10c2e64ce2fbb2aac84160df674ddfa750da,
  0xe6489b18d1c7587d2a9e051072298f6df4f6fc2e0a0942e94ed359272274412134584d3abfebe0b800a248936958a417e024a0a30d0cbba6e34f8280896728b74e9efc1ee1241425c2fb96e9d8ddba5c1911515e7abf7f0ede12169213a37b776de0584109c188ab6bcfbf7d2a8424371089ccaef3d96a102c9717912f75b7efcb6c8a392c9cdbf59ef8fd2a8102d8433961adf96a90dc7b398b34adf5ddf7cafe,
  0x1c211a8d755d13c7f14847bce8b970777e967fd50948d25973cbbed3766510d20da9825477ef4b5b0028a55a8d32d8e7f05852a38bfd78e27d90acc1410c5ae97997bdbf8b2000408b8e975b576619f18a1216e6db5dd7ddfb2abe1ffe71cc93aee9af8df810909681eb96b7f9f2df955f520a60de0d66ef7df9cb5629184aa69cd7f583ffc69c406a27664d73767d62e66daab1be6e6eeea6dfbc0a637b777e673f5f7bfbf3dfb73d7f7f7f,
  0x1146cd00cd9ae9656d80948c150a7378c7866109e18dced97cedce12a000327411aa76ef404028d408dc16f8ad900c4985c22cefb789808a034e60f574f5e1bb040ac26bb44b2fbdb628000416daba73b7cbf0a010140372da17cbf7c50c82f04317e3b66737e81c15a5391993b6bbdd9e2b40040248c3974e5dfc5300586352eb36e1bb3ec5943d1f5bdebd9f72efbf9f890202a11518eeeb8a7,
  0x10282345e5646df7c4e10119148aae6eda374290005899389eb25a2f15e80420054a34e7cd09000098a5a4aef369ef194810449469995cf7b214082b1a6b38d58fb7c5544e04b695a4dedbf3ddcaac08b12ae0dab7d75c3b14c832604ceabbef0fb2abd223f764a3d9deefbf595aa8046d8996ae6f4786fec12002aa8a2bbb63f41442a534631e3ba377d3c1a00408382cac5c7137800980dd1b95dd91f616,
  0x2080861ad765b7670b6300235d15ce777bcfc2ae0428550aab9e6f5d4e05014112148cbb676b02842950cdc02cf7d81c80580504d6800000a0abb46f1ee5dbbdf9f80412805c8d27accf6d0214852b08b4f76eecec6dbe39425ad55b97dfdbd5fec08222e34beeadebefff8db7020448072f763af827228137320776b2f3c6da088d077d523dcedfafc27fc3d96962a2f78dbef7dbf96ac808550ab1c74e5fdef155,
  0x10c610bba9a4f9df414020001776d8bdbbac8ca020a116e41ddded730bb70360a874731c7bdcab40016e0cbb669b75d7715a0070a64576e155bdde3660ed65061cbe779e782ac0ed0bad4538dee3e2cb00376e87e66bdae77c6da0492862075077771df88844201228adb772bf8a4482b219cd32dbe6a7efc08039224e49b7676f7ddfca948414c48290ada03a662ad3a8ddee7742d0104629b6acac5bec2d,
  0x30d2ca333469baaf79efc246005dc0359df7e1556bd5bf8b6a6f6ad7bb8557802198712d99e5cb57c28031db0bc6debed784c004a184cd4e5dc2f1178815022424e9dcfde15808585906e9edc3d95ae092018956a1df72aa3482159c1758f9cf15ac1007689768d8b1b5f7f167149788b2b69b7bd8913a0a1c23e12fff16ffdf85d900d25101565bbb256bf808801edae59e78ee2681044880c394f7bf89b,
  0x3288522c06df5be4ab82ba04b2b59cdd6cec37e600c14123079ddc108190212497776cff140334813a1b70dcf5f95e9d251450db4be2b3c2e88210b6b33637be7df72a81100c143ca8e7e5b4243a415b19d97fd4df20001515502eb3669560040ac4a534bbdc2aeca227aa839785df55f7be56abf87edcad9b7ecd9d5efffbbefcbf810a5048aef6b16f7bf2aa26f61d6fd74da5cfafffe17fe00119acb266edacb4f,
  0x219a8505b606bb7afe1db920a72445b587bc6da1000c11b1baf1b2ad44990d8bba6d5e7afd1674c02da849ee93c7e2100531315ae9d71f783020b0988c61b9ce2adc6031411579731f16a82a0c763cd255775f8401832a809b9bc3df2d5f2148c8293d57fb6ad3cd7ff7c006462c1717c7a2db70400a2933bcefd95f2d682241802d8ba6fc56b181091dd4286ded80200270b437acfaaf2ad,
  0xa18294e0ead3bd86b040c495c6dba2d9bec47c620a4e23956d0aa240e8375286deb5bb0df61489012a0bd9cf5760800556506163e54cf8d200144a950a9c5f86fb0491085a249ebcdefbf88c0040adc1b1e5ba6f9e36602a00422b8cb3e7df8d982c18132757ef6708941007c50de7b3b3f8b6013ba3d7481e9ef67efe96a3c0c1a15fced66f36f7e10108c134a65d9769ee274385c908c8efebd3f0b7,
  0x8204da269cddc3dee7e12285908d865bd2fbe7c2ed802031165b33a7338c6302a2a5a9a697d5efbfc0c1b455a36c74bd5c77c5600293521bb32d8678d304225289c2e9daec4db210ac51b0e8f8eee6f84e05211aceb1bb79b377c377c04b308266ccbef955030934e068eeddde5540820abd595cdd1f7c14009982acb13d9ef342b01282ca2e34e9bd3b112004a8db2ceb6ddf84dc1088019b36d74def18f,
  0x14800a02aaf5277df0cfc1210d0b272d33773defc4400424c58ab6da37bef04a000c4ad0ecc6baebb136020a81a71955e5e6fc4d81149094cc1b3addf89d804058b4450f3bbdf8a620f7428b320eef0d6fd4114909a1b3adf7de8a80001314ad70ee5d3df1e2000193345dceaef38640048556a8679f7b9e2515795259a9bcdbe6fd0980442a971b994b86b0022181794d97a77ee040108a1969d64dbcdfb05,
  0x44a09ba2ad38f79f08fa161aa497121cfb7c8db6440aa01b2079db5f15a214088c3e99171ddbf0af185514b4c0756eddcaaa02c236818ae7befc28120be44c466deb75ee26da21038aee577a6f0eefc05dbe211ba63dfbf0da84204b8b2b15eef712b04154b056eae6f86d7281036887155f7d12c6963e6ce0b66b9f1abc062aa1ac15de59df0d581a92a79d0e71b7196b7e859a148603776955,
  0x1110ac3a9c76b3af9460000324af5138b6dd4a52351cda2ccde1b6c311254bfd0c7addb7d1b7605b8134951b676bfbe1a8004899b078baeb71f8a6000266c3644e3ce040828489066e768376150309b8e4b8ee7bef09199d23bfc36d5dcf785b764b47a652905df73e47edba8bc268a5df8dd77ae53fa0ac1e9644a2f0aa00004ad538d768fb78a4503536b5315eaeba1def000044d842bb9efe13,
  0x2308b8465abb3af1b5c00006ded669a6e56e6e123006fff2b3ba8eecbefe23401613b7fad91bccf3bc123420458d93547cfbdf5f8486c6509ec569cdee3ee5b4002d1399366dd1d5897c0412dba1537b589f15090d92954f6f793ab04001250586c1cbdf426e071816e9b566d9ae6f8526a5813d0e9773ceb86b00a30ec0e31def7c7e569c08c55a07b9db5cf32daf52b2f301aeb365f7edab265a4423b39eef6b2ba,
  0x85036e2b13c77bcf7e1028b296221c8f77d16d780b20d10727b669f6073121346c6174e7b6813e804aaa0ab46f1bddbdb955f783da73a4e6d6d9e719ec51a446093736f3df0aeb008a626bb3c173d5efc1780b40690b5baf3995b0104905a6af3764fcb6dc104a1744d9e2b301c02294c15c53cf0048aa41528dc4f773f120408b1461b27ceb2adc092a14025ce3d2d6fc08ac118ac4ecdc155,
  0x2c291513a3777d1fbe1b00022b613d1d6d7dedfc560204858ab51b8ca7c59f81eca401c2db9afcad4204148d71d6036fb04022622f30efc6f5bf98200a5829999b1dd38e1a82001d09074f58580001563b9629d37a140900266b5827bbd7770a80a52148e9b3d6256800ac60361b7badbf2b6581283566599e77c341084c15253df75ccb6bea1280674d9957de04229284294b8eafaf88,
  0x2a89acb9d255cf82000844d91627d3df02000061d9511d1c040510a4df583c5bdcef82a044910d2544e37bcbbb89400b30b8c1cab6fdf8181016bee06eadd6f4e994c0040960e92f2debeff0008af35c4716bae7f076f002284e19cbbbaefc5b70902213b1b689d9c2a0b1645a176b70bde780e0084a245ced677cad40014a468d077b9d7e120050d61365ea64bdeefe08d02888117e66f7b89b,
  0x1c0a216981e1f6ee2da800a206c13b0bddf70328885c06deaee22db58104aa6ce2e54d40004280311b3def96b71460102e6e4f7a5bf6ca242852ad474bb2bd7c0a086572237662d6da3648608e8dc7a2ded0c420c31d171e96afe8a42bce6714d9ddeec6ffd84121700dcd67ba2741a508e6a99f0dee1adc00c4a62ec6b6f35de40002a25094e3b2db783710eca62b15bb3bc3f82,
  0x1012240939b9f6c42d612045aa270317976b94916ff6b65bcb7deee9efbf7bf2794a91d15bd7a1ddf680995649ab8d9f7be029001823491b5ae0c003016dacb03edd7a14282080c999ebb92db7329a2c4aab3c4b5f801831bde63376baef722b52448326bdda1772dbf6d84a16249de4f24b5b8e12ac4225ecef4fbf0dae04653a669f57afde96fdfaa9e816b360b236d7ca575a0505d82bcd8fbc3e557,
  0x20416832768abcf7cef1ad881440e4336dfb8a81a0b6ac50792f777bfbf0b8020105ca9edc6ed0702182a10372ddaf03c92dc24a4366ef51f031648e7441771bdac0f988800abb793bbf5bf1e3ec0b242b93ecd5b4dc0020c12389c1aab00884280c7466cbdf97b5810600e6f1dbd62b580b10b8f931bde7bb9f4fe05c596d45d46db00a80116a6cd095edef20b9410d22176debcf65ad,
  0xa250a6539b692ac2122091ba31dd5cd65b5004643284ced5c5b6b4088a4a76cdb19ee017e4709911cf63ee04211266ccad96efbd2fa01022a28d9647d57bc244a46476485572f6fc31323523f6571e75ddc6d42208da5b51cc6cfd7e556141308648daf6b7c6d66c1012aaa726ada6e001500e839c59b65b5a70dd53b3c6cb5dcfdc05622155295760371e1adce8c9218de722ae7de2fa,
  0x206141d3775b6b37210141820b37ab74c8c40060468ebd98acab1cb2d7d44bf9b76beeaafbe89aef6da78adfd3bec7f9128c805ac69e57c59d10108670139b7d02021806cb62dbc626c28ea30392cee5efb96db4090cc9136b679f05a89040e6a9b6eb22f0e00024705350baef7cb54c44107189169e785711ca3f4ab0537e4d7a5017c307a9ef72b6de9f25e45bfff6eef6fffc77f7,
  0x48125726a57bcef62208d4673471c69d71e55b302438d86baeeefafff0784094628b8ad27ee786f622001a6a6eb6b3df05c498e0854176aef42fe48cb86f6cb354bf3b3ffb4b828117188d3b96bb3f70940880260d6a23f41709141f004bb37d0069a544b1854ebbdee7c0c836da32b6897638050000975734e5a567100890495c56a82dc0458112d077b3abe5b3008144b8e9993b7be5b5,
  0x81a92e23562edbc3401820433762e9ad77e5b3c00426316954f7bdb1000a1b185bb745bedf5cbf849260f239371876eb5b8220b05ccacd89b75f854040231a6e929ae4a908011910ab177de16bb6256e4eb8cb2eeff857f2030940aeadb5d9429082411a5dae6cd7a3f90040c1c428bd6ed7d14583c2456dd12eedbe855600b53658b133757d2dae50c1060ddab6f110004ee45815eb4fbd706,
  0x4481b46497bcf7cfbc5740f32033193bcbd777df89c7fbaf9f77937d7f5dedffe7b7ff7f0f8a42635b6b39df5fbf0c000a03586a3e67730d6f1dc7d2a86c75d7e1505ef14235796babdcf727f7d6619491c4d56bd6ec3e0800401194ec177a86ec2e0f2027a6efac758d91030a9149ab17afc0e03d8a136a61bc19de20c2718b2c357afa10102196635ce4fbc0002d104ce2db3b73df810706840a895efde3f04,
  0x20b56292645ddbfa693910d3501dee6d3557df00f61e1fafaddddb2fa6df7e1e588816aa19a5a9cb5fd844a2723768ee3fb2a59dca02654d5bcc6e5abf0329116bb7fbb9f8f830440976929633a7df7c0808106157e865dfdf7e27be21851177546ddbaafc955b370aa941de9aade15520419906bad4e2d9e21122a01dc76772aa02a0c846971eef5caa89452568fcb0bedec7e10254803257ce57bf459,
  0x48160ad92a754fd2b5f8851247145b3bbd0aaa1d25a71565d6b6ecaab52b0d0ec86fd7fdfe3f7850424835b69b97df67f15490a0159429d95efbe8aaede3583bdbbbb5bad537b2b7418be006e29a9975f5f8aa084212a17a9d5bde5b681801bb523a36eb8aa811000d271eae7e2abf8422863ba4e1b6efa5b7a4422482e4da3d2abf810908d5b49b59dea954ca03705e6b656b977e7caae85f80d1ae992fc7f04,
  0x280c1b05a6eef3cf96b600252d0e239776a0c050a40859ee8d361000203a546cee3af7e0401261a08cddb9f3de0a00140c94b26ecf645810c216595db774b31bb0808866c95aed797df4aa2031891a243bbd9f4b5600300ccc17cdd696dba45608c2c9e75f0556822ac0cc347ae5f8b5608a84286b73a8b76f2b500a813584cdf7a7d2db3458532cd4ddaef45fcaa02502a0ab59f37375f2eaf,
  0x2970601d9775be300b9e1534cccd73a5f7f7caa0143040d66d8bb7a55400229992f1c9a96d80230a950e735b7d3e0a3109aa80ad97732d6c045353aa570d6ac5f0c2c25444ca5affabbcfc55402d0429d7a13b9f6e55080a11a6cbb8ef5ddbf954b570138d79b1ab777e933e37c4abba9d9ccfece6eaf0fe527a6ccabaf7b5bfabfa7f04c78a12919cabcfafc28220405ae7b6dd76fb07f4a4a558159abd6fedf106,
  0x4a002d712b5dabe72aa00891534471b6b060e20abd29ab56e76fac6600c13d521ab7dd77f7e552023088908ea1e9552a2e98bd96caddfbf7f93f8000918ba4da9754aa412328eb4a3adf595b00a156306ed9b93a782e012cb182bb40dee7fec0041c167b5dc76e5737f780c10823889d7767d7e83d668356b9735b67cde4aa0113446418ed3dfbf4aae07d943828e7e925500514c2897b27b312,
  0x1068015b53eebb9f12c92159b0785fd7dddb00d048168d1e9bb9df0363c12230c11edec5aa404a0715e6dbaf8106108c6318ab6fd030a0b0e40e255b5c54d80a22cfed7eef8bb8db410e8392c99c7bda75fbc6d001902485d4ebabe5db08802926c8d17b96d8204484a93a999c5b6020492474349ce16d004848c6e99ad9eebe95490305c0d235efe5b601c80b6e6a6e9edff6656b,
  0xfc136cd4cbbae4e7513f0a5f54c3226dfb0fb96afa46929b420dcbdde7055b90260320ba77bee7a54c124438c49cb65ad802a31c3942d9ccf8a9091148b886b67d7ca9cb25a2a961d06fbcbea9026b4372d966759ef6f297402280c8964efb2d5220900952c58fcac0400493b66c9f6f77955e9c501c2cd136ef6124210842430f9e8641006487351dd425c8a30329e76b9ccaaf,
  0x543099318f63fd6c2e624489c740b4ebc4aac12685d0eaf37b9d4aafc601cc1b13764f3be5abf44d2c0d95795697d57c202312dcaeb5ba2fcb58112510d3acaef3ae5ad01500b818ec6b8ad7f403011d01dd41e0006044dd3a6ee0c002908993bd4f662adc240154d8ed39b9b7bfafd5e66ab240d75c7bd714fd28115a1147b4f73dc2b05133006d3b1cfb96d430040b84e9dde3bf794d,
  0xb100749c3bbd6f2dbbb403830cd731ebdb48480290621a6ed3db054010a133525de9ea72b4202480cb1bdd6ddf82c031a0060fd8cd7e170046c18a2d4f67b961648103d88ceffdea4556ca240db4965bdf1a2ab40c9653885db5b9cea55640e9258375553bd7bb71f9f9809654ba5db37574efc7faf01407bcf2ecdc57bde1107ff5bb915a6d7c62ab0c0402dc5d6df5e3dcb58140cc4090575bf7955,
  0x199720dc4a6efbaf8aa204a44d34b69b4bbbe4494032946d9b6bb9dbf10001806e4ed5b4bdf96d8001990a4d4c97bf96d812440164a5b46fe5b300446422cece57b8ad00402c19755357cfc18344414cc999e5bdfcad40022b22ddcb9aef5c22c020632dadba5e1c6d6004884c5bd56bd9e0c0001b22ddcb3717be281934546ac5d172df957f7c204c633122e6beb7cad90128c3146a733cef81a,
  0x2112c4363aa38f686401430a41b92f778190806487351d7a12220880283dc7bb760528932c171379645adf946742c348ae5dcf96afe4292314e45b242400424438d6176dde554081003725ee777dd78b680a3078b3b3d7dbd7f2dbb0c2428b1db6b9760640a01899aed9ecaa2209b25c162afe4f2ab001a1e41734cbf7cba906a26c15edbb3e9570d0a6c8616cef9dd8aa,
  0x21848a0bb52d60f71001a28785b2d5cf7be5b5c8092071bc6cdedf3b2a9e0111322d6382d6c02440934dcbbed362a6b354aa1ce1aaadea240a0b0984a7373eb96db50a8d45e23a1dfbe4a5f29939a75facb7abd717f80612621dc7770554c40610dbd4cf45b6e0206d083c36dde78aae02209588ed182d58088218a9bb139df785ae5a2dc4df8df50f2fde197f0401206c19b36f2ad,
  0x2044a19eb974ee08084140dcf6e3ab77bee20048b1349973b373e56b0453038a6d1d79f15d6231dcaba4f2eafa7dbf0c00b1860e9387776b96db0054c08c0ce9e706808cd434a943acb5b080100534ccef5dcaa8220318264da87df2d584313024735df779f15a050c2090176d6fbcb6d802aa031a6b95edf7cad7519b224a74addef1840052024d4eebc6f52d4404836d2af5e3b9f95a,
  0x483940cb62de7c2608118992773b7df098002b457340eddece8d6e0405205c98ddb36f2ab228084dac5d352fe5580145836d3375b367e576802006064b5be56a40900dc66dcccd2b50041a0595b1ed3d807a221629a4f4de37b9eefc4820231182f35ee7d7e080c2854f98ffa5b9edfc1005120d7132bddb596db04000d03e6eadd7e559a51db5a14b666fbf914422406b0f13b96cefe25,
  0x113049ba47b77df7cb6b1253038b9e985eb95a80414842ae63dcf70832518a5b1a94f65fbe0255f581c1bdb677b9efbf2aa4490563857586f16b668a08acb7acdcdefc6ac50204c921df7b77837624920c623b36cb5ec8111851541d58fbc350912a62704b97ede8db7044004a3396db79df86de004b49f4996ec9f7f7a95f6c089402d1cc6f1e19c48a0a49cf6a1de15280466083a5dad879,
  0x1c12a460a170de3c080552c182b9bae27d0b64406803077b9dabb02338c296449de73e2af77ba28d60a3bfddbbefa064209453956c27bb8fdc1c41820c4e4e3c757e0010910075e58f600d801600034eceef72b5e004c88135b8b7b95ac003000b6b3b4f5f7c209848c86f735bb774360120233386a76ded7860240054aabb0f1f74180893611662b6fa40808180146ead66fc0,
  0x20b48d350f4b57f200511121a675325fc10220b5336a3b4e6efd400821641639b774f7e06660a9d94f2dcf768eb422506444af2e7cee081090062d5cddda42000ce0332e1bd9ec2003681ad2c5ddebec2db5cb90c17f4ceabd700014508db129777d6f2beb8002c8206399810a52449c0d7cd38b5b704068cbb2f4efcb5a055090cd6ab1bbb78aaf030623a9df5772fc4d,
  0x100974d4d36fa9fb89c1401199a3b32f8820111a0e96cdb0e3b12080d1156474dafbdde1bb001948cd349a6eabe554021195b339d75b7bc86020025ab599deeb9b9c0120520a1d276ed742c00248c6b3b1d371c10008162ca4d379defcb540620362b4cd8d37dfc10c12a0116a9bb4f1293108785510f2c26f8481840b29caef7ebc33805006b239466fdc3502a1943a98b4be79d80,
  0x10841574c84ad259b0122a81992a4cd718100905a09d26d416f0a0160da2306bc770584c942a88eeeecabafbf000140432b39c3b6cb668449544265db3916c808a240ac4c9f77d2d90001a5c16b5d6ed644975fdd5921b59b77aef37efaf8485a113ad2b64dc2db04a0b121673727b2f7e3d3c2808029cd2ecde2300a102a52d55db5d0b4082460e135ef99f626c01952149778ef3de7a26,
  0x11614c46d394bdb76c808432535199ef768b6da684941a46ddddef255b0450c84a993bddd8b660854e856dfd9b2b9f7de220820ac6ccaa6eebdf83c3e1185673b746ef7dc0b62220221b3aab6f3e0a0040d8cb14f7aed5c08e8461599dba375e782e8448182ae4ac76967eb0522a17162f775d7e0f612b058665a4c60b88304996ec0b674e02118110496d76ebde0d2409052e767665b2b3,
  0x5881d162aaebbbbee25821021994547b7defc2d86a08008eea5cddbef0528f8976b2343dbbcf050004c2cd87bbb6e810812804eaad974f86d89501007929eb78100022e88c9bb97b9f0680402e25736566edf96ca80c258cf2ae6e4d4000a436e675daf025c0200b05176b67aa231615ad02fc83b51d5044c0455b9b1b5b5254c0282a8cc9da765ebf143c548b1114db5b8e54f,
  0x1c4e0a775a3df5bf167ad412b0cddd776df2f57abb50546498ad03cf254a11102199aea1c05e508218ab68b4f779bf80214d62b631a3eafc2c1101432f46f2dab00c1092896a1def7fbffa0c0281ccd582eeceecfe054ede7f735eccf5afb7bfcf7d7f5fc80cc3a202ba9e7debe4821530b11b3bb0daaf12c004003349eaf4d8d0a44642d8e55dbde5c141092824cdaccf6be5b3a646ab94c636afe7d43efe,
  0x1216354d0e65ccbe26e170a5a3106b39f7b86de0022129ac71b3d79e15c450c149ad4dd1ee7bec0a0c342860d39bbde3367b929e3acfffeb6dbf777e7a21487a8742cdbd57dc110201b476d75aeeede1c100a84a462ca6c7626e1419295316eace6f61b6001d155367494bcde0a008884a52b16674150058da156d817be5540050825d4b7995ef2d90c40026ea772d79c09073a8625a1d625d,
  0x3241d9150bb0f2fc4420901a5fed85ee39f7e17bc0089005a9eb2536d05414742e0f5ef25451c0d294a4bdb3b7afb7f2ab7ebc6afdb63d9d5defd0a7c10964eca4cef576e760e814c94112a6bd3b8080001b50d46f773bdef0aa0a0491336ccdb55ce5c259046a895b1ffc5f6dfc43100b1db8c6db9e9deff10c80a25b31db19ddfb6fe1e73050f174cdb8e6ffafa1030ca9b7b53d3cdbddf38602725a961d55cd7201,
  0xc6048d4351a378534003221d96e2ddef816db5d6924bb467d69bbaf8d228331c5c68cebf4aaa8a8015625d77b1bc35a004fd9a55b35e7ba3f7f020089dd54a68e767df7e07f79b1c635d2f58edf7ef55b1a650369ab3fb5dfb6696208e5adf16ab7b93f7ef6f1067085b2e0352f70b34000009516a6ed01040205185d5a2beb71550a29126a37337f719f894004110e0b2cf7d6fc14102603168f7362ba82,
  0x6c413b2e696f7167b6140882072936c5ef4b6ef8234106aa3ed4b97dac00f34362e67eeecfeffff11199976777566e8dffb684c3440237bbfb776debee554c20a4537469dccd9f9520490120370efbcf15222c292359949bb6f15320035a4ba4fdee71568010a068c877d7a2d986920e791acad99eff812218d8c5736abdb9a6044084a240cdd96c4ed00855aa803ef764acb029b0385b9defddd8aa,
  0x21299d0bb42ee77bdbc5550a00745456fbdbffdfe5aaa067a997ab35ef6ee57b8cc003033b699b275dec55402356cb35cb3bcf36f785d0a78c24d24c4fd7ec2b029237262b88eedfbe13c09e633ee950f7af38ec2c220934d7de55cf6fc20000b156b9d5d5eef414029a52d36ba763f01004496017413aec554401891d890e7b5f65ad024490db989bceabf2db6116d03289271fc52a9c13138386fb9daf18,
  0x14051a6d86b6cf0411579afad9bb6e95d95512026c2d533565c3f15500298420deddd3ddf4aaf594c77ed334df7ddcfa56d0112a16eea4b971d695500269146b53a9980015119214af673832804d0cb6aa4bdd9f9955040c82c368995b7efcaae043f95b46db9bbb3eb2db6410c91a2cc74bb7c5568019a1db164bbb36cdb2a811020c6e99ad9f7afa55780c6b133778fe69fbebcaa0084b08eba49dcfb4aa,
  0xc027f1b34d8c79bf77be96a018a05a35766fbef7d2aa7c1bf07b3ebdff77ffffdf7feffbfe1092813a2cc5e7aa555d4105539d0eee9dddfbe00107fcd65b0d3c2f7e14502ba10b67b8cd2fc108839b19739c6adbec01244a11b51b59f5e6980040263599a19b5ea5b40209631749a8bddd2a809211132ecb71ac100002a040da96f60420260c6a9652ba566004646b245f3afaf2db608908f6cbb1accceb82,
  0x1000d32f0fb33c1204004dd64b4f67edc550182b2a6fc98e72f2cad0100b12dc626f55a5b68080a174260af2efefe55020142132f7a6578b6c822104e741d1af2db4002806e99bb3eaf716da00c9c0539c73f6ede77070000832da94e66bcf7e23200d588ba4d2ed3bbf4aa080f626e54aa3afdf96dd00205470bb4bbb6eeeeffcaa10950a75198f7ad45b6e28499962175aef7ebc55410c1622d0e7adbefe712,
  0x21551014f4e84d88842d9bca1d7a42db2020851d3749677cee15a1cda348cb26e26d86493b7df71b2bff3dfe5f888d45905b537cbd8a02281496ea073ba1680181a2505e3bbafe10091095a6d65a6b7ee0d011848249b4edaf8480292c8c5b36cf6623080180a1dd9efb5bc240088485d2d519fcb4a042142098ccd7ef16b0a10aa580e769deec5acc2dc448cad6a26,
  0x1801ac1c133378df794d0dc2a81896c3cf8b57c07364a10bee2b9efcdf7afa04a42a24b6cb8de26e0280501b52e77a4da006401751f3de156d0205d120d5b3bb78cdca4682592eff2ef3d7ca9020114774b6ebdf49cb484184631c375eb6fc04a4410e776ff27a16bc692911760bd9ea7b97b5f040b129a361b0f3770504aa1bec1796ef3a7e5eb4210936d2c67a7a685dc9c514334a1de485b7,
  0x6b8b4de0e2b60001a0a8aada2fe5b3000194389d9cd7bd2b404a5005776abf5b3060452102acbd2b97e280040e265dcddbaecf0688140ba639a7dddbc55402853016573e772291008c4b0b6d5bc6557c28c0c52dd89d35af7e56c80021853bb9c679bf954011099bb72d95d1bcb5c020218b2d0dbd4f39527809461ad939f6b804100261a766de9f73714a8aad34460cccd7b0a,
  0x107c845d1693bceeef9550a091c6d2d2b7c9cad0800849ad7489e77d11000904b159795f3fc000088c4c6e9649df70212002b625a6b7dc5b68000ad32d5ba6769f96cc1062163555dd5eddcc1844431435d8d8f7385802080c59d662edddef03c04d2883609dddc00210502c9a53b6bc2c80d025a16d5def3c955402611dd8a25edbefde556024c3b6cd7595fd65ffa9b44d14e2b6bad77d06,
  0xec8ea4b13de4ceb32bb4011421716368cdd85620911035869ef2ab80824855a8df473b8b3e000246c495c7be5d480189841caf67a6fb2a6024030b5fc9eb719f9530341808cb36b8d77e13068205a4aae91e86d40885412e9b5bb27e54c0802010db1ef77b810408f80d4cf777c85b77c11831a8eb3a6a85ae12fc2e40dc7bdf130200222e365b37a60c0020529159e73b9f84,
  0x481a166d35d5de6cfe553a28a3aa9d5993b5fb84020204323b12b6f9520503470ab10e6fbf0a546390009837bef7df95318696497359ba39f7d49760b0c968d0b86bbb5fc9da018aca6157ba7de739530061863745bade992a6c008da3301bdac00025581a2b5afd30b4c4008a3ab4dac6fa54e005a69d25d4de52d6c04014236b19aef5de0a0401049b44ddcef44920404ab373632def5df05,
  0x1081194d6ae35dc49008905085f73e888000d04d3272ddbb795a0c43645d5d35e777cfc5adb008106576367df2b58801028398eb4f7c5abe210093c193b19d7021184a2858725ae3e3280022e561c6b4bddf0260032a23710b7beba2db608610f771af6b537d9542280031b95caefacad012840bdb754a8fbf7080002b62cb6d765e778c001465375ac2c5ddf2db6449430a65ae6d9df238,
  0xa024a0d1cb73bb955e05312959b63560d504004461b8f76dd8649400221d5b72def7781c91088d2047bd6c860489e45b0bb1e37762ac00a4194636dbbef15080c5831c4b3a79c1800808044de57d7848020a221c875c3ef058981968d31639ba65fbe294102226574afb93f95500a852e95bb7599f95402904cae0751edefd828022042e4537d77b65a84106971bb72e90aa,
  0x1a82d52965b4a2db6720814b01da565ceedb2daf08ba6791a983dc7866426229aba1b7c5adf4d0430a36d9ad709b180ba4a58adf6716b400250a61e8d8d419b102e8607a3be4f8adb81162851a687596b44085205b5e6f235d829c405949db949c96b600404613b1acf02501048542e81eebe40c1080b09198efaef8659252864c50eb7702400514db6948e1b7,
  0x50128128cbb69bdeef81302c332dba6d3b9bbdf0705241319893b9cf64bb82292a213676ab8f7898102c0a49c3bb77d2d680014302a91bb7784202a00a1bc67bbd2b59884942a66165fbf0055a9422a7939f3dd00091425b534677b7bd7caa683284876dc7adcfbcaa02462184dab63bcee08c84331a7562ad4c60448ab22769b6d9f6f812c0448e6ac9b94c63814d4623923aeee5ab,
  0x8042c6966f6fb766820081a00ca0ed7b8400a0412d9adcbb97df7e000808c0badb9de2f8008448c0351dee7bf0000c0065ad3675d040c4342e8768edd760804226c90a8cfab16a88910d2cc52def7ba0d68401144d0d93cbb955804815848e8eefade1ca8838e07431ddd7b02002a8861a8dab9cf12808301b1b539375b0520455854a8542f06a810488a505e5d77b81,
  0x24583d65d9673bde7bcfc0001594dc8d8d73f32d688061a2a645b8dac56a0023464b5575d774f04265596c2fdb1f5afafe04114d08d94e34efb800000b45595b8ef1bc480026502caee33b77e2889110adab55cde58a48000b0ab7bb2f75f0cc144d101aeb379df7e000021088e8ddab77f024005846db65b9a80004830cb7ba6a6f75f7f0000c088a71baf6ee7be08a01614e8c6bbdbddde5ad,
  0x62421d977ae6d0580a04461d0e1ef716db80084662cb76db5fc81d00c259f51cedf6c36f981510a562bbee3916d860a89438576b8850002026c548fbef370da014b132ee6cee6ecf5ec0006212149b86ef3efc270005b91b54eaf725ef7c27424401b16656bb3137e82002249b34bebedfc080a21042a987ddeb0484200e894dd36275f9440050e104b0efabef01210ee11b75eef77600,
  0x9011006cb65b626e0081146b9b1c3f3b129a0416816dd75bedbb26c8409981a6b235d99558210819d56c6ef3cc56c2208b32599cc778dfc958428d06adc5e3ddddf82a24691063baab3ddeefa2a800aa045196d99ddfb853f18121096e96ddcbf06a7820740d6b1b7af82821414714e7b6f5b70200883744d665beac14f0983b411756d1f7b0aa90c40e5d1b5ef3b04c00036516843d84db,
  0x8053392cdbd77df77e0a0100bb6b1acebbdef3ef86ec0206d628ecad95b16aec5e2823aab0cf5e85400a48e124ce5e6b5f0410051a8d0b165f0f6d0050305e6e8d36d782a04d99b51570dddff9dbf0cc04040cb5b5d45dcc0540102121724dbf7da0b1080540bc6d6f641600b9289b4b598fb41400002812dcbae7e0a02281145cd95c5de5b68018558535269df785558442918b5505f7f0dd,
  0x88129c8b6658dd0520516058b932e577dc1602045684a6f1c5ecb6bcc4090636c6f4bd70cd00806a55c2d1af72108441a48651ee9ee7c53800a0b0658d377cb8b38400501c775d5ef3dd0ba445139264ac1b66d8206044e8b9649ec7c2ee050ac6849bc7bef8154602b165a8db2df77d8111031955b344efb0ff01058748c6ea4ede1f9e224134240a5d9f1eefbf9000114446a754d9e305,
  0x1a3232cb14c756afbbdfc4c40045c383bb7d3f6e16ec04a1433f7d9d599cc40204466b1adf6f6be7bc0316a0cbacd6a7776fb0120960a669581b7b77f5e04009906b62aecc9b7eef0a001a11314a4df1fd436c00074f5134697dde0a8a1082a294ef4f05c01022d348ad3e7e7136040824dac6d17b23c5a81700d288a977b7d42840008d6f6e92e79fc36c42409449a6a0fe0a001112cc61466df05,
  0x8c42a0b772f5c4dd805413682ed1b64f62a80111299b30598782a60060ae9eaedde7c9b418a032b1ba6352820022530576b4e26dc040223150939bf7c2fb0014b0622b5c7773814402184286676f2aa300010aaad7762a90102403167a9e4b22242632a1973dd8781c22684fcb767b5676e7b810005229a37136bd39edf61267b0daa9d68f74ef6f8244140ad6d4cddabd33fe19,
  0x773086f5c6cbde78df3888a052252576d7b8936e0082a4330d87ade2b5f9a083830b35bbb78aa2028e14c8636f6fdf856b004490299b626fbe337771c49651b1d9fedb5410583570dc73f13b808094884edf75efa10080c1fd945b773fb0fbb82244172894d15c7df7c1229421559b6337d16df3042d0e22ad7b9f26d000c0228b537b4052609152bf33fed6e8ff0232126132692dbf3f0a,
  0x6091a423b9b356ec8cd44f43751af9e3bcc26043016182656ffbf2baa32478674adea6f67c9ac15e2626695fabff7d7d2abe0a04ccda6ac8f7652ad0854848b33ad6e7bbf040108b12ae7adcbdf7a100112e0a3676d1560800190d2668ca76bcad794813ee76e32dd70db63007c166d6de3b3f8575706851731de6d5befefc0082250ce0cdbdaefe2cdd00a8a5257739bb12544814142acd45bb72ad,
  0x11532824db67def62ad0102312650933e7c65a41034d0e9ad739d7f6001083af728b6eb5be155240d6568c6d9eeeef9f4aaf8010412b469995e7df7e44619031d94c57b1a56d4831aaa84baf7cfbed2aba35de5fab2fc6f3bff86c0f50f675ab04c63dc21244287b5e4732f3c1154a1a55462af3df8cda684416c5b705bf7f19bb989191fcd9bdad75f0ffdb1242856146c56efb9bc0a010a615b73adb4fbd06,
  0x2020b64aed96f5640cf4255328f01bc2680c102c62d86a5ec13204016493b9bb7c5221212268f46777714000a4051361b72a6bc00008a5189993b4f04420460ae663b6dddf1ca9086092c5337636b3c10484115962dbcdd6a13005051445d5b9dbbfcb8aa8080d9134ce8ef5ede5b6c800468526c3edc2daa4c435ff2573bba535c12112a8d093837bbbc200081f16db9eddc77bec0,
  0x210632da4d95cf7df7ee0d0004c91b5b959dad028484004d6db6aacc1a04103c5b7699d3b76fe5482210c163974f6e78494e4c402a87d762c80980d282467bae94bc2422c0cc91944dc08440a8b732637c4a0021002d9ca7af6091ca1cd4d6cb8cbd712801c0096dd9bd2def94dc000a481c6ddb3d16d80088c206763ed7de1204424810db37b6ef098814847725dd7b7a14,
  0x2284948dab7bae70281045a169aace3cb7caea158887052677d95acc290224ebb9ed2b6e60204ba8536edeb2b7d808604e91716acfbee04243b161d4b4dcfb05a200056a60b7abbbce07c0105009d81bb7d760962101021588ed9dbf051080969728e59db834105452366da687c6190040a949c971dd9f0009816cdb86593d6a52e2140914044bdf895a804453d8ba6fbcfc53,
  0x980d0a2adba57bc15005854866193d77694b312002b5c5ec7c68b6c0380a65d55d68fbf7f0b7185062741764bddcad7d80d0b4816a39055a0013296616b2e6f94b308a03669b68ddbf2b6e9a82318eca9d95ac286063121bdb270a5cf935114d5adec7c136caa8f44aa97ad7b37c5306001b2636ae9ef04db615208a335cbddf44da02a00197ac36f95b62060706b8b5656d,
  0x42402d71aa4fa0a90081362bded6767257c411860d6164df75df2a608264161597715fcb5b0042d84b49e9def9529bc1020667da29edf3dc8109449449393eb5e6820d40d246916cd73f952002544350adb3ce140051404aecd3db3c28011016c7657cbbd200000341869b62f7e0a0084210136d9ebe05082050994cbe3eefc2d800410ee2eeaf58fbcad6148f106d2bdece3dbe3ad,
  0x6b00634ca6ca14e01d364f26ef1b9def6040282b1333c2bdb3e130251044ac371dce12a00025615adb19f3f03c585aa3642aabc77df0f20109212e357d7a1a54c2190ac0fd59ecfb29b008985acab7ee38a6c4004071b9d9cd7772a480a98d9cc9a9eb7b794e800286aeee52ed7dbe0c5499e24d1ecdaf778bf6c002114a54be3dba2e618899a26b93a5e544ee90a260ee51da4d656b,
  0x1a208e2c9d82dcefdc44002896b5b954797b3f88c000d085122eb7df9520104156a922d65f71184014a76e968dbd79e8940041b2c6949cdda000400a2a17bd2f7254800012caa0f4e9efc4600094cb2db2c5dda8c0151124b2da75da37f2ac002a2c6eba9ad0c56600924c7535da6ae0acc002106a1b0fb9efe18d25404ea2ebe78e1ad9000ad2cac9e89e35b000280303b732f7ca9,
  0x28308916f769765f7a074201b14ad1db39c77b7c2d0020420d3368cfbc252082b04a587af866e0208487596a76b982820a11a58eb49b6efe01018548cbacb377b09ae854588e9d83b5c19810a8d0ba717a329015011c772cf419b081101962dcd757be04002ac114cde67bbdc096928423527a8c676044500946eecddbe07b140b10b256cd3505b402310bc26bad8e14f,
  0x200c40626ce9e70205820910eee8dba82f890498c1576d7d7e11895286175f3f4ee7b4f63f4ad12ee480f33de7cf8b68c1a3c4c9569fadf61bdbe0050a151b72f5ef89b1018f17650aefd7df42db00120026dd0bdb44d55086090f10c677911224855b179bf82dac230b4345bcace752b6800026aceb26a3bdbd1280502ab2ac0f5e77af894102d2655b25950fa62d6000c514a1c76cbdf05,
  0x32850803a8b976e52d50c20516d1d9df5c8c700100b43299ad7c28082aa129dcd948fdf6220150400bbae73e7e040024a840ec1f02a2028aa0dc55d99ce299c0d09b723d3beb7916ee202545164ee5eebe8cdc044025314f1e466e339294938c59fadf7d16b0200e41af61baf77d8b30110190ab74bb3a13c04133a66c8f6337d10c560d9c8773ecbf5e9062d06c28e666b2ad,
  0x856094a5e9accf5c44010b17ced57ab6fa7e0800900b821b6e0800132300d99db9de0001400b36ac3777704262285882657d6fbe4b4100a2980edc6f6ee041051a5117549def7dfc50104200cedb35b7bb7c0840229007b8eddec0808020065dceddefc4a00208ca34d1ef73a0800080db7296aef3dc5a408282802ddbccf5f8100923188adaf1ee7400c61b935a9cf33eefb788,
  0x44529151d858d7c28c4851c0d977f3a9bdb0002d0499a8bbab6f2080416226496f7773f2d6c099104686cedf3c0030145066ed751140a0850436387476ecf020008444b9ab4b7b8a418210b197ab05ed1400022513ab9edadeee047028d09059eeddd888400625a87abbdc5f8980110c8a36e69acee0c00a232e8dd9c9bbb000040c175c5b657b1f52a802108095aa3de7b82,
  0x28a6964d264ebb2b68044424db667965d8f050009069537526b8ee3344025865a97565a7d7615d080518a34d5393bbef84e00182295ba387b75fc00012a05565a1b7dac24112401acf49d7db06500809a664d6cf3fed8200c153633476daf1780081030a5daaaa5f800201145c6cd2bd6fa25028c0db6a6b2ec6f77614000542d93578dcf740b62044462e93bb76afc20040322c1b63b76782,
  0x200044286376379e0a0240323946eb58ddf0980028444b6cac79c25242e49a8cf29dd3d256070563699d0d5ae1400a80264f4ae6f77efc2a2800295db33c76ecf60504040d10d8dda6bf6140020c18b1336d7d2b6ee18d12302d37397714f800a086c957a3a69e26e00408e8464bbd350900051218716d79ba0b004f44706cdc277b97c0005223426d0f0eeef95b60082861364ddf4dcc9b7,
  0x40152195b37894efdec4ee018108691736befb05a01835625bae4d6f5fbe08308131a46cedd1b96f0ae001910db446b7e5a29808032065b51673bf828004d084ec469df7614204a5621c5d4e549ac00481e658dadb997dc2b000a4884cdad38efb77c28000a45192d25ee3efbe1500a09052ea349c795f0000006e4b57578b67e13081068a26ee5269c1400210b156dadc9e43480221504da4a4f7495,
  0x509652c1cd96bf06c050b12b44b1a77cfc140238449814eaf782e8230d474dc3cd0a26880922926bb52597de84801001b5aa0ecebdd896000523621d6da61bdf60a2440336c0b95779d5aec200095515863bf7302811488954ee3428280610957db2746cf78a4200211b651a6b530508013125974e2f72cd004096c651a177730000340c1a7768edeb7e13129220d1b61df63dfc0,
  0x1006a096730ec3bbba7f09800d0cb96ecf76f676e7b81000a8284d89aea1dafc241640d4a1b61caafbdf0d02634d50b1bb6f6ddf42a4081486b99bb559cbe2200c2c9b031c59a7efc1a0086c906ed8dc9cedf85a000135d6539972f0a9c4422aaee336dc69eefe2800202946659bd79ce020068a99d57a370f3dfc400a0a59266bdaeae41002265d5428babddf022003b7975a27b654baef0a02844512686eb78fe0d,
  0x2024823191b773895006850c5d0d9dce7e25400420b1d0c9ddcfa55401026316c2d4b51757c009202a531a2f72aa001225270b8ab5e42a80220d2e2668767022008a2ab13aba36f3bf128008a29b5ae475ceede044081118bb62f63bbd8ea8441814ce1743cf7af050020252b8d307bef6f82800086acc4c64eb7834008a065705a0bdd042fa52438b1dc1bb9c27f402018364ec4eee79ef1f17,
  0x9204186e37573f3f0bbd452132a0daec57e92a0420064c0db65f9c600025b2bb395bcb5e7a936e1448901b36cd76fafe92a0158f01996a779ec554040144b8b63acf542c0087c09aada5cf6bf86ec00c201d66abb1f706c8128263493563bed9e1b6000d6090b73aebefbe876c1024c20876eeefa5b500d21423912eef6ddf936f81022333366e9fbdf0b0010312eeaa67797bd2edb940aaaf5f59bb2fefff7955,
  0x49034ae994a97dcb36014930952753338b360000c6374cd47beee2cd0054d5845b6dc8cb78ff004cb2132062f79afb12801084a8638cf5c6cc4a2208a2da6465bae68aa02084456a6cc97459a00931f8c6da35efc9b602812c62e93517774950008545ac4db8bed0a001025135b9ab5d7703000010a6dcd666e060020ac75c55dcc7cfc36c01242159e6adabbbd01004226d64b38725bdde177,
  0x490431ca33de79f134102348732c3eade4ac000aa91a9e666de6e25000a4662d6b2f6cf22980008968ab523dc7cdb20d0083419a6bdbb8bb8d6c0109511de3b655f829e000523178bad58e8cd80018ad11674677ff77c4baac81b7a9adf6d77ef55f6efc09315a216a6adce8f14a028a92d34dcba8d6966c104268c39b2ab8ea59b01403436a09cadfbb7bef955240128c6a4ee8bb7bf1ad842024c961bd3a59b,
  0x248cca56cb8e36f154089944e9774da75f2b6e0020d4636859f59e2a002228628db4edc14000321dc5dd358fbcb5601828866193def7692a042332552515cf77e56d8001641898ed9f5f2b6c100585186d67def52561c3831537394e59ffbffe4a8000c0b062e7baf95b649849090ded9384ae0214948590d65bbeef89400b4941298acbfbef8284189025dc53cf7be0b801140c7271b61cee25,
  0x1042db06b0577bec08110a29725beb9a2500144618d956b6eec52e2e1120b69875ec709c4151546db390ef02800480b8a5ba98ef8500101442ea5b975e25109180666373aff5efe4b40140348a51d3672b6c0180b1356c83cfdbe2b0001108b3aac56eef781008302698d6d86e7ef88006c013950d97bdf2b6c0241105b985eeddee56d80064c69b61aceee525d0080b252cc16b9bf14,
  0x1044432496b8fafb128004228ec6c52df5ddbc4b003011091da7b3b808287a22b6ea5d5d38f85a0448320296c767b094002900ced354d760780242184e4875ccf7da3d4205096180ddb67019085494402d1b7d89d000904c192dcc7ddf14c14070fb9770dbd572ad8090a61a5aadb772ebc5200663c94e477cbb1bcabd80805846e96c6e9d7cab60008646db52c5f52528002218b2b36976f14b,
  0x2009825c391eed74adb0813280e846f75f5e56d0012c22ecdadbb2f3cada50c24c9073ff7cf5f2b6c400581acce3779cf95b6208594712e73d9e7e4ad618043529de7af992a0104064d975c1b7812002265a6b8d9876f6f0940003458a9b99da73714c0408aaa5d984df3b718800450d465553b7288800a00d4b665b3cf37f050410414a6d92def9a44a008484d450e9eebe8a4000121aaaa85f3ee29,
  0x28112661c631dbc5300060870635ed7efcad6500032a2b37bbe56d834182ceecd776e9ef0adb0000084d9ded39c888101921454353e586010140d53756957dcec4002a0da3c13bd6fbf10028862361db4b6eb2b6c0000ad442e6bdbe56b04483600ddc6d775de10001829bb0ee71f7856d0010296b9913e73f2b6e0048146b92435edf44a000296696e1d3654958006a054aea6a7bf656d,
  0x81004bceca57df3c4a00a02c9acb92d779e26c0047419acc69e57a410100c056b33ae5fb829000c48ecb964e9b6f8a6250830201fdda7b68a820823452a676dde9f02034a5a44a75b776409400449b310cbbf4bef15a002808a0c337675cb540022491b15db7435f784b000aa18637773bcf8aa0422b486c3bdd5ce89a02040a1d653d9bbeb27500144431baab697bbe000048869939aea6e11,
  0x818d198ecb33b000068d4a70646ef5d890010206b264eeeee2989008004dddb45b47511014803a6edbd888900d9545b945ef3f179820208ca1d94cf7f1182282c0e43b9d69efc5300446b38b1b2dd3def19b04009190cb076dee1a008058cb2e87b9ee20081513398ad7c6c5f10000b0a76929c7bbbdbe4b4008145542e4dfbda2680640a46ac3e7bd984401710a6974e2eee711,
  0x8184b394bab7f9ff900000452098323d3d32980285492a75dcbbe1002690c53aa5dc3a004008ac6d95bd6dbc7000042134b583b2e58804205801ada566fc0]

set_option maxRecDepth 240000 in
def quad7Colors : List Nat := [
  0x12063d3654b42aaa4a989747559b6fb47bbaff63bc74d2b411d6fb5cb542251a09b25b962daa6acad0caa9ed4ef7a95fabfb44274c5b0f57b62e5aa00155497565a35a2b562c824ac23277df2d96d1fc4a249374574df54d2601bc41c6d7732acf0ba90a5157cde6cafdd720f42dac555037ef152eca1a362d28bd1bb2e97428a08dc876e67b956a64194d58908b5e4cbdeaa1f0136302e2de2bab,
  0x848022d826edeedf956b05c5a0e5eb0d9de7d2aeb55e1b26ce5736ab7c4ded7ef4d8a5d865ec66afcbad631a285947df35e79f9557f8901524b428e7dde3ea961e4912dd116ee2e5b57029b497d4baa7972feaa60da52b1562de7d2bf54501cc6221bbb5dff952ed962eb5f9f9fb72fbdb35df709f933351c74f3255ae2315a25bc6b4dfdf52d6b43ad10b2e6ae1bf155506d043506ba7852bc1262aa9b9355a31557,
  0xc50571eb16addde776b57eaf1a18b6ce19b3769f2aebe9fb4dddd7efee3bbdeffd4e87068cb0e5da5e3e56a84131509ab6ecf3d86faba95884b612b72dd3cabab118b46c6b072eb98aaea8df5032a51f62faf6bc00a93f0e1b56779f2aebc14d02364b5275e569e90d6946fe993e7b17d57c0a545b70de73e4aab8a25498b41a5f79e57690d14a550a667bbaf2b6ae552b2149b1ef6f85f530628d495857639f95da,
  0x2d1549ca31b7b05b500e2890ee5ad4bbe156a4a3137c4ac6eb9557c500da6153fd8af7d2aaf1a20c0a74d53fcc5540412d354689ef2555182165d0319daf42aaf90a146ed84c73d9555f30df6bf2fd2f76f3df5f77daf5e912558d8aa355b345658714a9646d926a5ef1bef964cb066b62ab8b66565e03d225b31b3db7fbcaa88d26a32a43bb994b5eb3082a0d198b39bdef2b55d8efefdec6edf77f979ee1df7,
  0x4280c18d9aad49e555c002aa05534eedf62b50889ac841ba3b57caaaa15780aac5ec7795abf7010668659dec7795a854425a121acbdcfe55d2855282f0b4deef056d484c69da219b563df7e5748849a55b28ad5c3ef15554a2d104d4ed25e8da710190708dace4dd2aebf0ac2f9788d2fb7ce2aafc4046144153bd8de555fc3141c90a2edcbf7d2b57b53231a09bbde0555d0c8521ac6635477e5aa,
  0x4080828ecadabdf74ada52f01fa16ce869fbf36fdbf4a2168c2adaeef3af38aab9a231455b9db6ee22aaeeac75cc4ababa73c5bf7eb1514c29754778e6f2d551d6a1c4ddb5b68f8aab0631546d6b163acadaf80489095bc9b71dfbf2aad10c21a89d9d9bcaab9820a822a9e33c7cad5e16a494c6d2e9a7ce2f55e0b151c654f59e7dd2a5858d05c10b577bc15284b502066bcdaf4aea94c870472abafbdf9b7fa,
  0xe9a0831246f7afcb76ba850a64c754bbb4fbcadaf227116afca6aa77e555a14209981e6b23f2bb4343720976d4c6f7cada4046c658447b3ef4ada2092290a574edd3bf2aa2c82902d49dadbcfbf17eb5c9358a83953d3decab59543077116f397895abf76a6a1613a9c771ffd76f81a49371886ccf7dcaaea464a0859a4ddb7df7f2be550db0f24d8b696e795d6d808b24055ea5955648836c59acc47da35d5,
  0x1dda925915767734df36fdd7f46a105624cdb2efe56d460447d8da9ee7bdbe57526558654131f7af9574ad02681bb29ba2ed5ff287222be3d7b7ca2ba6840d4c982d93777bf959ac32459059c9e72db502231a5fe329b14ae6a3d54d87bf198bef5fcb5a9c3544ac5b33fcf7afe5775809241b764c2dd2b55801a3506faddd3de6555c600a19a0ebaf3cfc55ac2121643a9cda2fad9554020a920dd9dadd73575,
  0x190845823d7dc7a956b97398801be7773f15556e1435511d67ad456bb0704c423a5b9eedbefcb52ca0052c4e3736efb2bb741a7ca422d35cefbf96d682002bbf1e7ddf7bedfb95575109689d1109f7e72bab9103694c974de62fcaa9c4c380cb67bbb7f156b164c2b31376b4f42ad7201d3f4c560fbef2aae291552561374ef77bc56a8a9c4ab345aeb3dbd8ad326521c50cebaed895dac1baaf1cb013efb95ab,
  0xd95826774b6bdd3bc555d22e41517a5e0fcab5ab104a8b2a8fdd4b5404201599b1dafd8aabf114253ab137b5db3e2aa814487b540b66dfafd2b54727058907a35f7ef1557b0104ec26b3e1bcab365147665325b5efd8aaa0811a3328ff5dddc7e54bda0ab0e5236f4ef8aab0a90c4cc49bb1bb7c555e1083047e687dddf497afa0c335034c97b75f65fa990f18ea6ad5d8b9bde4dad005575a64c75e555,
  0x32130098dacdb3dfb8b55da04c403bdfddcdf7becaaace1637106857f2b5480a69b08addf9f3f8aa4d0867126ce9cfbf2b550a50c0955baf5e48aaa4c285b54b369f37debf95682830d4159a9b679fdf956821a205eed78f5e77dc55520450db9da7d5ef6f95febc8a5e30b497efb6e3dfb72ad21813994ca47b94aba846818595db654f7f2aafac2d2e9efc9872b571c99121e85cd57efdf2aa886f402036eb5abe555,
  0xe4102a5256ed1f3bcab5f70a030b4225e8dfcad38b3a0580f75f71e65baec088891726aecff7de555841b04bd2b995efde5559049928a53b6f58655440682109da8d53e7caa8e272050a4b5f6f95749140914d2ebbdd5fb655ac0e2992d5ddb9e6eedf9552bedf94a25bbbbe2aa8ab057ba6966775bf36dfbdfc18550162eb57794a908521ba45416fcaa82222003a96fbddff7f155124327066b357dcdeea,
  0x3e4016acb3dc9db95b5e52291996473657cf9576c28940a731b8cf3e794d502d232da55075beef9e5f97a241d6aff6edebdbbdaaa1301c2534637baefcb55f8b426c1493bfaf7e2d54821115055fde7b3d716ab0048cda64c767aafbf7caa8ad124cedf64877b7ecafa8210a06a2b67bef7be9554c2086a695f7e7d7ef2aa921800d66efd9ef98aa832445335edeffff77a56a84265a68a725d7df7fff2aab4208545edcbe57ef2aa,
  0x4951a1146a56fde5555023d50c955bdf8555228c296e52b46c1555245402dc0ca3dbf155af3016ba8b137b42aaaa1446c43359e6792aacca9102d957337cbf2d5ad82592098d667dd6296ad0058b532cf6ed3e2b5b182688553baccf1f657adaa922c66768bdeeffef9534b42a2c48665f1f155bc24dd04ccfb6771715ad488c1b5b0c3b5d7ba97beae013422c969cb0fe5a900831027a6dee8e72a9,
  0x1e8344840c2f455b44a012c4734d3cfe56a1180072969bbc7a54a744601d94b46cdf8aedfa381528e5d59eb2f9955a8041a61055d7b75f772b568901a0a5a17f7df9956bce50485ad9df5dbff4b5ff7a8212c0726d99763e55ae24c91454f566f762aba782415decb2f777bf1554081b421e5f3e93cb552911369498afb35f2aaba402195a99aebdf4ad5f2c04139a97b6f77bf4555e20c510d9aadc93d7e555f,
  0x9a1314e5ae5bbeb6555cee684ec9873df4bde556c431a209add3d77da55a228262d2276ebde5f95678adbc0ddab7aa5b5fcab7fe870a94a0e859defe53bb8d0a7fa836d79ddf5f95eac044aa6b11da9cee7caaa40d20bac3cd47779577584db0f82aee85df2aa98322695086717e5aaf81cb3c392a9c5f7befd9557404d38a76c9cf99bb5b5c143fa9d5c6cfc2aac7850585a561bddfcada21181b5d718b66b4aab,
  0xa00e54aa474b7bef8ab58a102c09a3b7bef7df155f4445528357b4eeedf7a9adbde99d213326cdfc792fb5b44029642de388ad502040c5996f6dbeeb36aa0a091995cb8aeaf3efbcaab50a215baa9ce8d9caaa11994594c6bd7af7cabafac205133651effbe9f2b510a8f106135af7d7d2ad6040d1cad2ecd5daf4ef956d794062ab9ac9c7aaf95f56082e08370ecaef7e7957ac0486cb91c87d5f5d95ab52224dd84a5db9f8aab,
  0x2140815ade9f5e777d2afd44c80d82fdbf2fbfff72aea4458344016d2db7e555e13e68c55c4bbbbe56a8064602b328ed7e8aad240a29e954ed7d7cb2ab482c0928d6ad386be55324986a6c917d7bbce12ffd976b8c1d0be5ee2f2ab7b28a07024be4fc5574ca38ba66d479771eb2bfb7edd00266144dd17e5d5681d435a3277bd914ad00a99905d71f39e4b5c48a86286785b5c56a82b37ecccaac5efba56bd,
  0x23123235aa3e2fbef2d546216c941d5fd6bc4555420f9d149beedcf6caab40107611ad9def7c0aaa114152d0f77bbd5ca15669bed50aab59b3bdd2a9240004277aa557c7caa8cc500b4d0f3ce2aac04368c947665df77dbef2aad00aa468ee5ef6f6bf22aa82251ea2bcfdafb7cab9910490ca2e89f7b1556433228e923baf71e95aa60c590ba6e72d9a2d2a2828a4211afcfbf955f410ac5b024f2eecfc559,
  0xa0850e64daeadcbf7956d8102873409a5b4ab5204ec16d06e2f7e772bd5a0014d888c3adfbde55a948a596652d376cfd25554a0dc06b4c8f5f57f4aa58280f142f7a7dc54a124c15b09b6ee57df7caa9242d6c40ebab9d5fbcaab482504d53dedd73e78ad548040a9ca72bdbbf0aab0018662934fddadecaab0898d1182bf7bcef6555a40cbb0b54ee92afe5ae6001933ea8e3978aaec0811029aef6ddf072aa,
  0x1b8184764a33ec7d35e5f023232ead2a09f96a61005d7565b393bef94ac214217b142d8dbf2ab7a01994b626d37a3efca57292883165e99ae49b6be698d65a52f9e5fad71b108f4e89ad70ad5402301aacb9bbcfbbe35500bab22d6ce7be7116a8009032f1efdb6abe575462ced8b364d99395ad03368ba2a8eab6f9e554000b40146bbb89fbf2aa000b524514db5c7ef2aa204892c0ead6ddbf615b5,
  0x3007573746b795f82ab4404c61d2477b4777f29ef5182aeab4a4c6bcfcacd36362041f5b4f7a53b74424214a88ef3f855ba24e058559eee6e7dfb94b600369115fa76ddb2fde555000492986e5b5b6fdfbe555435202a4a37c5ef95aa92496bd9cd8d5daf855bdcd1844e725af2f7bca9560c35ab354ebc3b6555225980aaad2becfd7cb55725316ff4876bbb97e55fd5510a4dc93b3bdebea5a5e35426d8b26dae49bf5,
  0x1215d0bba865967d79696010e8b5da624f9f969a421006dc6eb7d7bd7caaa26540282eefbbd672aace1496041bdbfb7af62aac46a01769855f5f96affaa4a0db4a944f77cab97ae4869e3d6f3ffffcbfdfe88220cdc92b87bedcaaa760b75e9d512fdf8d73fff089c8ca8d70eefca5d12da0316562ef3f296bf9424b292b5f5e6dbae291207571db377df29b7c634291ed3eebe15faa00342544dbc9acfbf2b75,
  0x4808a0d0ec7dd7bd7caaa0429d605c9dd278aad8f1180a99a3b5f629566d858fe8998d4f255d8491d288ef7bbdaa574860624a926d4fbffff157e5d012b286f25befcfcaad0b45ab1028de8bc57aa00041b51b0cc6fbdfcab58914908335855df6f2aaf81436146175afebefcabad05126c416fd5efbbb955624c0b592d95bbb79d2aad0c2c26269eef3c77a56d7cc739990b6d59f57956b03878328333fdedf0ae9,
  0x2b54b453abb6d760d7ab78dd09b59b735f7ecfdfeab508080fe4a73dedbc5550404d40edcd2f7de73e952c0000c2cb65dfaff155d0706462b5b377b8e4aaa9c586a884c2f5befbcab5894801ac76e6ebeae55504425443a19e17b14bb0828a35a64eb6fb49750182b61a5beb15cbef2aaf090cb352dab7e7d95b7efcc40873db45977cf2ab6424944ea1a9c8bf92ea84098a465ede77bda55f693808f53a59f79fb95afd,
  0x305489eface9bdf3654a0c0322292f1ebbaef2aed42201b48aa4df3f255040b325a1aa658fcf96aa042740a4a75f3afa54a0890274226b2fdfaf96aa0152307521b9df456ac08d6ca93ddaff636c5aa88f55554bb32eddfed86d7ac09b20b36571d26f2ad404200dcd73def3c555812c42d4573a37def2ad414cc29f7d5d777c72b948c0910cdcefa9b6adf955405f6e98a50e37decaab09264d51671b63efe96b9,
  0x180c4f466fc31f3e12b42cac05512af7dcfc4aa2928940aa8cde9f9f94af1f043b11dd9e4f2576d2820da0a7453f2577f1060b5ccbac74eef777d2d282811b4293d72e97b7796b24428940b571f0695283400a93ce9e6f9cf95aa17122c76e570fbeec96a18061dcc9c375e4ad8a3851b4c332d5d2569991066d865af7115f5688c864ca5187dee4bb6a0900695393c6fbf92ed28800a4e5972bff6ef6555,
  0x1500a06baf6ebeaff495408524b52985b4fefe4aa800365452bbdebd86c956022412f9dfef4a7e93547368066ad4afa255414124a446d25bbfbf92b40009434cc36dddf7cb5540066ed12e34ef7b8257d180c00bbf46fabefde54b23130a92ab736f73d852bf026448d31a6f9f7efca55007a8d45a6c6e574aa440364c8d0ee777dce55ac42505c53691bef92aa02332ce252f3ef3e93752308c66c31636bde4b5,
  0x20e05571297c6debde5b540708d8cb088dfbdf9f29508c649145b35ef7ddf955a9008816b963daf392a8066d2c54312fddf96568c0101145f3f7befcb2a100a511b6b2dda58ab5]

set_option maxRecDepth 240000 in
def tri8Colors : List Nat := [
  0x1025c3557e3a6e28a5200b158505526f328828430446cbb8fdf8ace099187f2127a8edb7f1b0401116a9d4f7a7b8f8560220b4b46ec9a7b7a7af0c2209413818f2ebb7dc07c071b0ec50ed30f059c0098252def4aeeda3c90223238559c6d1f6770220a891e994db3ea10422264255b4739cdf04e8200184e646fcf481010b022a7adbdc0fdf88d08d5cac77bb7689e38b981166ad2c4d5deeafabee,
  0x1cc5385ca7eccb87cf80f009562150936bd7d80580d345b6361b563b407a0914b1adc56c760782cf000290a951b9d5df7bce081b002b66dca77739c08008528d0e82e774371e0120cc8316aaec25f0000413195075562b88cc4816466264416f86f1ed4487cdcc6bb974fc902291a19851bb8f0f80e03e90d69a96aee4c224c00bbd8b533d61b3db905fb11772e5a5d2e07e2000658d16b5cd77df7924,
  0x3b952343439eb7d338672840aa013ccf915c005b2531b77542bbe0b54182c561155dc023604b2f04a44defbe7cc01080e7f024eb9f7cc3c80ab172359376e1631216410e350ce79ebc31841858345753aede77610301467061df36cdf83354c95d05e782fb2c0028f0991a5277efc00065f1a467d5c5d2fbf02c1cec6302a58ed9f126604852449abbeaf6d7c57e61120b922a836e638,
  0x10011943d3cba6f7d02f882805620d5179f24be91e0449c8e3fe7ee0163288127dbd773b1fc401009426cc99d3cfc6605168630aef5be97b7c0aa1142dd3a572796f7c600440a80df3dec1e778420c458aecb634d8e7e80008182b8a3b2df7df7f80105525cb61ac727ddf01010682a4458cf3dbd28c010582d0d9659bbd7ee5184144b5c014dc7b7305b45369644af37a5bc2261a3687b5890eed7cd8,
  0x7c480520e62ee7f0245208fb9b4bcc337470320c2d1b3332f56e27e4da411576b58eea5def0081680a6ac7856f581b0a0a601bb996ddccba00ae55b314d7f3b697dc7243237ff94bdea7fdd3bf0504b3205bb3b974e6fbc81603a11a8596e73900c07b594e56a8cfbe80013a10ab76367b5fc1b21021c6694261efb88c52f65270ec4dd0f91f1cf4c56fad40bdf34fc0c02b2f1209c3eefc16e,
  0xac34a56c6deac9e89fb800812e31419a76819d62461463a7639bf2668e0210ce21ceceb991a14484454ddcc3dde09820a6e870bfe7ce7f030cc4a2b6512cf70f80970c70a8eee8ff7bbe4011240aa65cf8b4fa0c40158b2385aedebb33081021141a95a9ec5e210c033465b0da7d11d38c204c2733b399075722c94d15bb9de9be2588c80aa38587afd7bbe88aad9486a92bdea6377292,
  0xd0d01396baecef1f6efe10a2a523b639d0b77bef8804a0d2534eda36f77c050201524396999bd1062d145312ca8f7667a2c451251552629f7f06590222e39de8bedc700015da27162e3a3bdef828081b846626edefbfbe600080802ccad6dc9700004a3a91e1675f0d8f9592c9a134ed1bcdddea91f9c43192af0c736b39187798152ad8b771faf804610d4ab23a64aefbd2b65010581b5e4579c83e,
  0x11a4d2b9a2f52d27810c52d3d9ab6e6cfbe7f7fe8161075d6decf5fbe4001053136ee23724fa001025068a0edfbdc7183e91a862fe99a79bfbf003348343fa67d7bf027fdcba20abad6a7d3befc0324b8545f8744b9a02300343bf1590777db960583d6e136577af4001014569899b9a3f4029000ee345d63bbdb8240d0abe752a725f605808d2213754c9bcc0904421641f509cd7dbbf8b0,
  0x18811d6bf54fbf8f8010846d07bd534c5ef5f7c001819067e378ffbd956d980c31409a9ddcdf77c002141264bb3339e584003f18edcb73d6ade7fc4b3fc1a8f56ef777964c004e0c067bd3dfdbdf3800485221b66df677bd40182c51eb2f3ac2e3020964dad106f51500eed743117b6f675f7df03e2a60638dc75b7bd318301014351b7bc7a489190904914d4e9bbef7882e1006d427e7d7862fe,
  0x8135409e35a4777e12c0148d435165b1da93a9a01101a1d14f986216181a89c6f1de53c9808002184e6f706c716512b1617752e007dd24abb8c5660f817691529864c736dcf21a0589241454e747c71413040dc2ac8ef4e8564385187a3dabdeee77932c039f1944c70d072e21e8d138767fc373ff8008d91ba7abdbf7bd790000490da055ef9dfbda0000428941329c6fe00,
  0x381dd4aa4da87baf020d088ac2ab1acd8ff02f66a81373f97a9f5dec1be30a03eed9273ab4e467e2d14c546debbdddca614d81cadce5864a3cfa009854aa60a97faf9db0108421c3e951727be7c050230576315ae93efc43022b48a924bb3dbf3f0e820383c40aae73ffe0bb0424488b05f3bbba7088b4048917757673dfe54f0e3c30b41cc757c3280c360d860dc74be38a21a04278b4ab7a82a,
  0xb1a2814f48df5fbc85c01a4311bbffb8dbe95fce0000745856675f7c184651e0ce5d959675ef2fc4915352d3abac2da9fb166390763b13966dcfdfc54020d01b17b036e7ffc1669d17525de5dfdceddc96801ec144ed685cfdb865db40908f37513bbe82b41448b6dd1b4cbcf907060406210dd6e55e0b00d3366cfeef54c9b82b07030692456e47d7ef915022881a3ce333b3bbde00054e43395bab36f44026,
  0xc108a9952ed257817da33e89761a56d8f3c0b09e0a411b3c7bb640c00321d3775975c016440c289044f0fbefde404098447a65593daf7f20ec528ef663cdd5de77f2845299b15732ca7a0dfbf592a9b4496dab246492bde58967376b6dbcf0bf4427028caa60f76def8c443c8144363bca6f3c168012c6849edca7bd7a200010a0afee25f3cf826001062f8b771f2d7efc29a651142bb6ddaae3ee40,
  0x5040018cb7057244008499da59873ef7791c8e292c441b03df7bf216a285091598677bdf106010a20309b9512fe50b08407ab1a76cb2f83242903155dec5a80cd0484ac468ecdf79e05800c2bb9a52473164370a13b626ea1bb9fe400829121af76cbd73fbcab80854a30c2b8afbf86291231643455dc7be7c48a2045114016e77bde4f6087a4508b9dccbafefaf610252d828b676c9062,
  0x1498e13147ddb9f25ba01874b85785ccf6ee3fc0a0b1812c2ff3759c705635185c90c6f6f39d02808050d10b64f57be0e100263674c58de577606400b669928f2eda75a03040a021f13ecf772adbe0c2a5744db1cbb7ddfc5a120d0b1d18d2fb773b11995d8083a98bbbee808084428fabcb2d66dfc30c23a2b979d19d6f77830101425244b2a13f60438a4a248a47be75ddfc220a142d06a73adedbdb803e,
  0x8210d486d4db77180000cefc5f43dddfecfc0c422530d91d437f9ff41040806856720afb700020b490634377e386080144fa35c6f6b3f70800284b94cd396eaf9001385102eaae6d47ef6fc1302142a13484bef7e056123885347f5df671ec062e09d93ab1abdeb9bf41aa07408d898eecf77b876408306d85034f6e7bf82d946881bc5ec769f7bc2d13220c963765f33df089041b0ac58d6e12f930,
  0x502882e1dedb1ccfdfe09b1c87063766377cc03a1241108b03f7afca931321e1dab6acdbb9e720080d71567776def39cf78242052668e5e9dabbbf7c18182401f68dca77a30010745d2376fdd14f9f40e80c44c127505cfff8350221120a65caee9f4fe42090098de2eadee7f701012c48cda69c79efd91084bc36c34ecf5eb7df7808948c22b0ddc66ef1e0ac212ef2b48d35767eff000122171acc177acbe00,
  0x822520ac9b16d7cbf000012c185dd38dcccfe0acc0119490a668ddfc320582914122accf7dbd98d8a956b1afbd1ba79fde10002990e16cd657da0068942946cdea7dbee0090d0c148dd39eee7dbe000b725491246f53f7100010113fa7e47b3df7efc600892134b82f3ae9efb81408445a2ea97bb5efac18184689b2dd2cbfedbc8600208544b706dc3f7e7e0991884b54f1deec3b118016ab6c79950deefb814,
  0xf3fd7dfdf74eb1bcf6e3aaf6fe0220496fd4abeeffef8514401122333b19c87a20321719449dddb18630006a030b36d1edf86281150a55d4b9fcfbdf021008059488d5a7762e8134205d2b8db4fdee79200883442d64dedcbe7be7c40ca14828ee95a3fbc820010261119b6b6dd0381041c2d1761b676c0b0000000656cf7e6c84006ca0a886d3a79fde4740f6c583b44676658c800bf3e90e6ee376cbbfb88c,
  0x40112d0f16d99e502e06969ae5a0f2f6adf81344efb4f8b25b3bc6fdfc22004730d04dfdcf4bbd8148824458ab476c477dfc84ee22a28ecec69edbf02fd00106a560bcba9d7202028b286e3bc2777b0162885a4ad5ccebf7dbf0103050d60f1bdebfeeaf20819a9ab8b32ab3330365c2e1af93b3976edbefdc17c00204288ee5d3bf104000a52c4224779fb2cc80146848cf1ce5e37c0c8428410589ac7b5907e,
  0x84ca2859b1c8be480461926719dd8ee9efb055080a0d14f2ed5cba05006a90d8b70addeeafc0100118c936cab38fbf0183008a65655af1ef5e048011716236a7ecfd5017100b775a965bddddefc9e8890d042cde6d37afbc0b100e4d3b2cabbbb3df40a001939727bc6b5b7f17e5f00d1c36891d9eede3723980fb43f68eaedbd5e7e020a058dcd37679bb5f72c120405104315f5ded388220608f4f4379cdb79c0a,
  0xc00591b667832ea09b449042dea1466efbf9191084d6cb3ba7ba0a1d042a860c51dcdfb780540ad86f0b66edd5f7c06c200b85b18fb5aadf6b82a2021a339359d5a443e42d006c66aebd6987f88612527624d9dbcf244697a11666f4b8bce5f80d808952b96c846bbdf97839a351023e6db3ed66fe3a945a0b12ca5e75c87c811424996ef381e5bde04101050dd538d35f7f02522084cda66cd26f832,
  0x402410aba2eb71f7d0390019621955ef5daf7d6d6befb8d0cce5705bd9a4122e00429974eef24c840d14b6093abd7e22018eac486f5b39db83088088d20aec5f7be0a0b88093b94b9d759c1f4108950292275fafbf02108283336d53b55bdefdc4c05628b52cc6e57c3bc932127aa0cd4ecbdcfdbee409633af30b46f53a0737fa6d47d8bc375bfbdfc17402147028caaf9fbeca3061fc38166f9da9b7e02,
  0x408243398b2db73d0e0002435ca05e3f5fba06c95122852b237b9f7e24208290506adefdefb01055a036eab0edf76d3de02210d3e4e8876d5dfbbd0500804488f246f67af7e6c63afda0aab8e55b747fff80402d321a5a5376bd040a848722b5177720000311c6e5b493da302c4f3474dc551ef729ff060185b1af4e76f1bb3f81d8671a145e4c36ef1c11b2432f1dc5f7c3d7b820006030ad76e3b5bdd03a,
  0x601380733b74f30a641a4d62de2c6dd67eff010109c6effb2bb998fbd824011159a861da8def9fc30840041f8771dbb9f05600848282a5780db0099a6db375b5d5623fa00641436d5c9b79f7e1801430562ae5b9ddc7735c36843150cfaf93bb100222c2e435e5f7bf09244076f6ac0eb99bc08dd3608eb31ad6de16ddde0c088e6f2dd97cfd00913563650e3cc8e0e0a86a24b5dd8eaeef810,
  0x840b0e65ce7c6ebf843348f1489c7bef9f833fc2690636a3bcf6f67b2fcfe16d034292c3479f026124191fdb1a98df7c6cc444069962b50f944650432a5a42dbd7bf088004a0b054e78daeefb800188c03dccdc68f3e0c00d0b347459b27deec7b81200561b069eec699dfc008284caa513debdefa140121a262f27b139f7c11e880d474dc75bcbf004a06f9a798b6a79fc28c011d737554d4bdc60,
  0x120a13617329dde730d300154339b6e17b337c1678200a06c935fdefca84107a88aa958f7a7790c0112647386d37b9ee7c4018a1e358d46d3e7d24000a86886d8c9afcfe0200804480bb9db8f7ef82b200514004eba385860014350d56cf76c3d8000025889b4cf4d3d320204890964e9b7e8000425d79528b9bdbd936700142619046587befe870a129ac6a953d9ae778f810051506625aae57979f70e2,
  0x84cd23adb7cb72fbdfc00002dc838638dcfbe0640f9345c61b1fcbef02c8800ec0c82f7b77bbe18805485090a36ef6f7e18e12042c60b7b9a3de01770510ce343449a03282474650b339def11ac7451b9636f5e77a9f208048989d1ea99ce17660e829485d7e76f3eee0a218cfb259116b7bc48848504b6db6fb5dd6fec0840466272533cb79eec8003216260d152cef7c0100830548b4dd344d1a4,
  0x1843b9a7b58eef7de20e00c6181c2365abb9610410058ab5a177d8820c54460091d5efba6f7142a109aa29ddbbbdc4003ce910b0bbb3ef8601029bc6e3915b6fdf7c158010b61cf0b7779efbe12c34dbb1d0d3a3b9ddc23042172b1347defbcf81a04120c02aab8f9f1192802042ee7afdefbfbf18a793ad89937d1efbbdf3ee0580059339331cfdef78998a2a0b068972f37dc2111375c4eb92eeecfdf7fc12,
  0x203ca4e3e8d8fd9f801017591b9053a881ca415f1a8f3be38de0b2e11388f0635dadf7c12872c518dcd87eef7e13a38b8d0d8ad0d9be57fcf9534aaaa348daae31f911868b14f117b1cefe88421822b1edcd3ddecc0640417119771b36de404561628fabfabcdef47f20101025c965eccbefe8352022c27399ef46ee37f0a708081139bbbd23981500440e2d91d99a73b055b6d25521355dbc06,
  0x110f18764deb33bb6b82b20220215ba76bdde581814f2e96cabcabdfab57a822b3ee54ad45dceefe0ae32966ee74d8e6d3ee258840b0c333758def7601c081044496675ef3bf88258344095e4f1bedcb02a41b2a0ffbfb73ed7e0c2a212037fa9d4fbefdf84e289e0762acbdbcf75fc15da80105573b2c9befbf817512144ec8a65af73f010056ac58d877b1bfbf09602822a2fb32cef7f11c80e16c73627249c942,
  0x6092626d626fad73f862805c3d7b1b55775f7afc464a04891612e5be7f07011e8626c574f3b6dc0a02138b5761535de77bfc640010435a6a6ee722c0e1218db0dec337bbefe06aa13234915bc7ff77e494a004396e1edb1f776f40e04113f72dc86df7b685b1818e0897aaba5ebc8b4c41be5751d731ee7e071416110932ce5c0482616162de4fb70fff8000a10a49f99bb6e116a788934db2e6bb1c84,
  0x1a8ddac9b68f5ac7c0149ad45b4a6b79b9df7e20083a5b1b71e67bb71efd0028521a08976b8e7cfde40096c18590536d9f2fe031334f42dcfd4b1cf7b808080a10c657acaa9ca00428461cb9dccebb3fa40cc0027c6f5933e7a40021592e0f64ed6edd98005645d87c5d6dacfb6052c02485884b0bf61807840aec66a1a7bd5fdf909120e462aa85b211c12140b9a0ef99b777706302151b2faedb45ef73f886,
  0x400ca386525cedf736108313ee0f7073667c362205388ea2a76bbbd5fb5eeca0298b686f3d24e704e6950a1f2754ac5fc04146117c8ef3bef7efd0b30a0119261173afbf7c33d05d3e32add72d9bc422c4a8321ba6f74aeefca13a86dbdbd4b932861f095f222f4ecfbdb5f6f7e0601a08db508727bddfc610102c0c469edef67de41001100d19f5b9f3160015dfc3c6bb61dbcfe3145001a0b139b6bef9e40,
  0x200822d0e4edbbf604040441b6526e6df1821a1c0d005b73f39d90aa8d0b90965b8f3e95ce181e16aab49c90461013c736e5a6efc0600008660dc539cfdf86c04342261b8bacf6bdfbc020498583b8cd9acc8020283d4c979d55deb86c91012063bbd9eceef77700001d4f436a6ed2bbfbe82ac98543e83aa7bbe7dff31ff06850dd109dfdff3cfd8440422c3286e3577b9904580a4535235eea6b806,
  0xcc6264cf5e4d7afbf11fb00180a9d6b1bd65602c51215123a4d9bf092fe0d193b9e3f79bde3ebf30124029da348e7841880a431825b7bfcfb7e028014170b538ea5bd7f200a124285c1ba63bd4881ad11c7cd5579b74f88ce041118a4b3996f3ed094d1a95c21ad54f74e40442895c09c5bbb700aa460860eb97b75cfbf5d6f6929a01d8d6d6c771fc91c20469a39a548b7df02b2060c6338b4af14de2,
  0x40201448b46d3b25c403441b16d4edb45d43c0054c84dc7f649ef790b80824af8cbed9d72c058102604b3197bdfbdef7c800320459fbca5bd7915c941e2c9a3a531be32e7008a6932879debbef9f0281034126964dde766907298a8b8985a77f71df484802b0052b9e65c79f900e264104de73633e020446880a1eeb4cbefe0521056a7a697e4d77b1c0a31a9045cc5773e40be048615360e696efd88a,
  0x4639f12399a450d120513b15e56d57b87c0a8a8c4ab1d9974bf62c2f1200bcc24bddee05c200cac371abaee7bde0112185632d49b5ae9e036080471f1239ab7b0790000416e89374dfbe172e2a264768c0b76c67085008092f939bbefdc0814518585325b67c19d47b9eb8fdef51becbf7fd9d7f03399a39513fafa7f1300b40ca0a50dd6f7dfbf244581c074a6c767b7dc1ed0e2835a35b75b3bef702e,
  0x14242824676d72f5fbfc88807042dab1c96cf7be59c8008a346cdad6280806394124dc51df3f90a11424c1c5b4e47bbf82d000b0a5a2d59aba9f000244099c8bb9bbcf37e01042165a1d862a6ee3050180244a2d1bdde6f7f81c0504c42c337a28fbf13bcb6836c4b54f79e3efe0d00009c985ae2375ec00809011d1c37739fa22ac299004bbdd9ad9811c085a244a39683ae880b48d818dd7b620,
  0x730c0bccbbad8f5efabd67cbc1849baf17dc9ede02b163f7c7b5f3bb9feffe77dddfaffc10b20f49b4f7cfe2e00831428af4d76eb4050029103795de77efa0e4e40a971d99dbb6efe2788155082abdf3b7dee0701e2070da6ea72608a814492996f767da6fc0484050cc00ee86f7fc9b0040054ace65d8e75dd07000104e4450f6fb8f9250410ec60ccaf3ae037007a4d2fcdfcefa6faff5800f1218adb7ff5eef4f9ff14e,
  0xb852371592acdec77f48248640bdb6eb3edf2c342024415dcbbd7ca1c486de95d3b936ea1e7415800bdde1b8be7f3ee606bfe05860b1c943b97b7a3243222a0173797cfa4480a82c2d19559b0fcf800001811998e6deb9bb829054a771b7619427386205b72a655ae7381633628ee483ef8fbdf09208b14db6aaabefbbffdfc22b02c59a5b63744cefc868021520edcde5ff70b852ce12b2a3586dedfc28,
  0x602065416ef63b928852006270176e790190c41880a53b2adefdf94100082ad96cfa33cf5f830050426502dc73c882006948d865b63bbdf85900569b29b0b6e3dec000094062c65defb3bf43761008218531fbdf5ee81804006c35aa4b7cf7b82842146c13669aeb09f859ad5220d02db7fda777f244009f270cc5d2c79be01110092277677329fc709556823a5b133ede4333c20aba391ad1df52b0,
  0x807022e77e50ffeefcc620150aa530f17f6efd810c6a83e7c5cdf22c128b901f037cf6dbbdb8918008047fc6bd476818040212032f70befbfc89651921e9d79eef3ddc20059c1437ceedd2def11c800d038b454ef5bbef804042454526b96bad7efc1202bc961965754779f80a100089a292d5cfdfc0f800954db13ad79999d85a0322108e09dc73ef28210086a941bad198c300e6c9c2b2dd4ef73ed3f9c,
  0x24141ca734d5ccf7c5102199156272a793defcbe10021325b1de39cdea300028c6053babdcfaf7a008002f0637ac9d76e24003e062e8ecdf7bbc4580e237218f374df7bb8860440213919aaf2e8c2400b14c66b673d16dc6181a2428faf1ed7977a880020752ee865a92728002088b6232e36af762400229cf87565b6fa7839180102f13b1cd1fbf6fe091ca9088296b7b7c6ff40142d942a51ae3cfbf158,
  0x6080e2aded64e79bbe198a2251331d15ef3f4d0c0003445961312fb9efe000455a8172a79ddd61008d080cb4ed73efebe4c008404eba67a59cf09800984441b2d3dcef1604019d1a213bb60c3b1142ab91daad9f78160628090439c9ef7e16c0286646a67a4cedf410002ad0d7456b6bef7e603a0cc08cd56567c2940955cc473e50f7bb7114008968ce4cde5d5dde200111415ca363cb7772e0,
  0x153065b999d1ceb563d01253c170181bbcafb600282c145d65e66dfe7e0088411562ec6eb9dcf7d00000c80c75e96ae4bd88042450db06edb69e6600420ca30d6793ddd84000042923cddf6cdbbee200156e7d0e8af73de7900040f0fab781f7ba7df4406c488d689c4bdaeddbc01140571ddebcdb6aef841813229194dbdd775c1009082a99cace739f78002416436d5ede8d9f7000044e225abf227bde4e2,
  0x6930035a6bbaaf7dc5390502312ec6d0bebde14800042c0db66de5f7bc97944a0a29d19d4cf5af85924661494bc69b2bf01741d1caae3351af75bf8f0381aca876cb77cdee4240222c281d69dabaf86f90225831cc9583d6fbf50021548a313267ef7c80841a2c53d55b3e7e6fe30888501a6897a9ec3ee400083a86716e4558ef716800c9d18e51ca6fac7b100a714330eb3b9735fa10782158c26ab1ee602,
  0x7c744a7218a597b5e87c0c0ab55316e1e3726306d09898531608281a0cb99fab6b7b983fae18594f8fbbece79f7b079620129c9c71c9da75f0702a3c5a16ea13ab7dfc45f213d12e202e95dcf21428420b952cecd7df50ca0480483b57cf8bf02c00681882bbbb7bb7b88249a74213912f61185bc543c23b9dd3f0290505a3a9ac27b773bcfe02000c24c07a71efbf20c001401581d6d5fbf862,
  0x40a282617b8677be09ed804208c7cdb9f3efc34e8a16a42d3d7f4e3ef913804446d8bc9eef79cb140880f045e5acd3bdcc2483059446e561de3dfe0002184c2dd60e4f57e00502a488a46fd7ded8d1868825d3c929df6e0805c14edd9ca9dad59be0a80c05a49c542f79ee7d3460059a318f1559b3ddc00a65789773e8b7fe7bc58c187fb4a0736b7cbf20af0927562777b7bbc01402a41489e9b77dbe016,
  0x20512684b913b59f6ee21cdab45026cefbae71868452b582cad98f822f3686e098bddd77df7f13050228d1f512f59eeefc610029c0cdb44edd9f87a50b1019b2ccee3bd0c250d64c6e90e7a77ede0200266286556a0fe050207f2114b3b3bdf84a088f34c6f656cbe88040832a6d557b4fcfc15010240398d1f55fbf01021135d7009cf672f01256e9dcc96ec1eebe7b79a7f8014bc30d64f61f842,
  0x82c5a441b0bbddf3bf0285882971dc65e21452418095d3b50f010834e54d69e6b376efc192db24c2c0faed77f91d665240b8f2673dd7f11211308d092f747ec4882906f88b6967bff4158824854dfcd32dbdbee01001119c22ee99fbc1c9d2102d1ccae73baef622a104492c370def8e70800d05647e6e5eebffd808950058a7b9cfa3f04090044cbbb7d9dd6bbdc10082725358363b6bb2dbb7,
  0x216067699a270f80a001140da68eaafbef21420a13aa375e93db3a88f049a1e96e2db4fb024002122594b26ec7f232080c382f2ee9bae57f018f010285e4ede9f3c0a0216511b6c75cf4fc17520a280a3e986fbd07d01014b30948bc77abfc00094a2dde636b6edfbe09e211f4155959decb028b80d1622e9cdb77e19740081b269545e7a37c4408104d575aaf83df13618000b8ad5d1f7dee10,
  0x2422016da261f77d182011139970b67fdfebe0db90040128ef0e68fbe120008834d2bbb38f9ee16c109941ea78f3d3f7df8125461790535e779fbf13000c054ed826bafbbc0a828b231399ecdba1fc49500380c74750fbe0500930a0ec9cbe696108400c4e0c6cbadf9505101a534176c3d1440141472c11161bf6fa02f524c031534eee8fe200802684d4dbe6540428482bbcceee7beec44,
  0x8e90cc42e377bb777de2ec791b224e706b8e82c4604cd18b5cededf5ef0106d8424db37acf7a309205108d74a37606d08821a0d9dd5f7efcf84500768426ac752f5df83228c1401d2d6439fc410000f71726dee5f08c4e60e09887ef7dbaefe2808248a54a9d9be9eedf08e1302442d0de18ef7bb0000c2c0548be6bdbe18d1043384a5acdea6826002226250b2d77d1dfc1d08b38615d81fdf73befc36c,
  0x4d900171d5a1db0c000005075471b5d7efc0043900316bd771f7eff20802168b12374ddae7205800120e78e66d77dfbf090880010b25926fb6e20142228549b5b8ec22e244599124d995df6bf0a04452ad4736171fd3fc0009021837a2ecb48e6741e050ad45d8b753e13e7c188a0021be4ebdafc0257181bf44dbdbefe4cb00000c8b98bdef6fc0e002a1005285ef2fdfc8e0a050db995936bf10cc,
  0x15422289335c173c050841ac731d5e196daf7e0808404ab27b27bbaf3de338001434cbc9b1b2bcfc1f2006082c679d95fb8d80301150a0b2fadf0c5b0500930b7a3873d79ef1900066163aeba3b9b102000488c418f9b34bf7f0c001001a23b26d9e79f0000002367b97562d7bc38201212077942fefefbc610431ca0a5b56a3ddb1812420dc2cffc35477f1681818e12b78cef77fdd1408082a0186b2eda02,
  0x50143921375d23e0b1ce55a3d6ae937b6a6c6fcfd8452c9cc658db80d9c2026a66a15eedfbf05705f10b430a70e7bf057c0144126a16ee0affbe0203053af24d77a86fbe404822caaa92f65ad89e1402932c1c5b495f45ca84f5326decafad3adf88480c230b4cec16f212b0c01462889dd5de21cc4600f162d5df3def888e301427841bb5f3df3f00004231586e4d99eb3e03e180534f87b2a5bb3f8d8e,
  0x2a2884983b95ee7740b98ccb4404f55eeee85570f069ba531f333cbe053680c5d13553d8ef70327440b50c2756af03a008330cb3c377b5c7e040091c00b119fdd7e135480cfc355693d784c72428086935c59fb975f803ac2927fe96c6ed9972d090255cabca75982b28227652ca5ba7cc98f210024674e8e75e0ca8444054676747777b80d48128aa04eb6c5ef80c241161604ce9cf9e11c,
  0x88407ec26b2d71c13123040b78acb3b63496100c8a5935bbb057085d4a883b4d6cc5a4322e8c1d396e0f8660660066258dbf6815245044dc5c73affdd0889a446a4dcdd6db67dc17b2a5ec0d0b5bb63c6d7c293006eebd9ba7de0fcb403088277572f776c472010d9790a78b1b7d825e41107334aacbe73cf029cc02589a5e69a7c12ddc975be39da35ad12050015b906ee8f37ef906,
  0xa54893d82b2eb6e7c7d4c039bc92394a2e7def049c66b07611df773bff03610362725976a7768e5081101406ff6a4afbf2068430a831d376bf5f80c6ed46d0ed14fe7ffcfdf186000d8a432766eeef1f80b016412b4bb3f8f6fdfa42e001044c1ecaeb97b907600f051308ddd1efbfff90094345cb08a707bbb829e0d4adebbb3edded24fce08370923538ba87c860761a5560b6bd7b80eb0025a4d95d3b40c2,
  0x171e786fbe48e76e7c123eac24586b665c77efc837f01a2230e95f3f82e802024cad7def3dd726201a16a10bbd6a76fb9f20a10024752957a3effbf817340f4f6ee740b67df7fe585536526ced25eb7ce0effcc1100d0d4d7617410404a316d7ea8fc0db0f629252129e6fe40823104786cddedd5fc49012543c764e787e054b7008afbdae0f37bfa0a9548db2c1a28aadfa41402922f4cd7d7894,
  0x180329c524b9ce7ef7052845a1b8ee9cda4ee2da448228c872e74f77f8027412e9b268fbdefde8842c11dede54efe67af7e5ed40040c48caacde7dcfc070112c285af5bbbb8076081b2d9733dfdf08ff8005b4885ce676eafba0a709136035ad9b4e5fca15c1ee438916efbca114008882097b673bedfc405494c4e315dbdee7c26dc580f38465bb5c123a21c8c6c9dc71bf7e05d3014d6822f7be7e00,
  0x689b4500ece3bf125001065788fa4ed4088a2d03c9d96d4af77bf432c00b0d211da63149148050fc9754be3bf0000451c10c78dee7e7ec05730d82b3874be7cdf860500a405763db67f198015015270dd5bb6c04210f95505c94ef720040a8702895bbbe5f7de3081286804e79a678825bf40aab5bb9de7f6f81c809868d75895bdaf0520248062a6fa64fdfc05107fc6e9ed5a97bbfbe08,
  0x462da082d770fbbbe4c00444285b2ccee19bf86782044de5eaab5de5f5fc1604201a2d5f661e76856c000150fd5d14defc20a49e26462a959d67e3096fcb48ea234dd3bf1a41d1d16c61ab9ddfbf8c6000068fb2d598fbbd84a090a1845ccded8fb908850836c5b4aeb37dfbc4e400a5445e4eac54ae19ca1061086c8f7dc8440150e0c5d936fa738402088b8d2968dc4d0b5c3230fc59155a6ee90d4,
  0x1080175d1dd3ddb741f860bb25dbce79eddb7e0ba083d030011ef7bbbf83385d5638956598597f0d908161787665ac3ed77e02d359098de5c579df02800000af4e991ec468044ab027abd87baf6684480b1315cd85cf3bdf82520790b483b9f1f2fc6049dc60bba5b663de39fc04081b78362ee87bd8c8108036372695bef3c7808034086c9beb2d77cc40050a642392e9e9eefda0c143a4b5ff6de9bdbf4a7fa,
  0x4c8226970ed3ccfe48e0089014971b4d9bbbbfc087c29133b8bd7de777c816189042e2bab2afabe11204e04dab3752f27f2478827051faed6eb982644090d8837ab91be641c0c9482c5c5d33c0f84a453a237c6ab35a6fd02a20850c505dd7beec88c25090ee9d97f9840f081b6d8bd6f8ff98f328014042c1e5b799c0530898185cb339dde1085f14371a71d35eed7f002a6f2a776dbbdbb3d6fc40,
  0x1c20e4546fb5a9e7c2d2089821a27ac2de7f1301356c6d3a1d37377c2814abacad5d594db744f800082a3834776deb94388268749ca2bc7d75f7f2010940d493b6bbb8a480ce08ab03a79b5efbf721720871a0e226edd77ffc2ebb08a6c81b2c9e3871ea2d439651acfef77a38970a32ac5e9b3d8fe1052afb7703525f7781da9ea565cad32d7fa782c4a75dfc5165e8fe03954412612b79f97fefc09a,
  0x30c9ae02365b97d88f168ad32689bd8ef7ac460102fdbff07baafc60252016b1435eebeefc910e0445a5b5569fbcbf018080190b51bcee7aef6f807c009b38c6dcb17f24708523542aee1fb3fefc020941841527332db9fa001a02b06a92bae779fa058138aee2a9d2fd4fc27252114039ecd76db820480d94ebb1b51c13f8158044041cf89bb6fa0043a0be2d3312fc4d0e4c2366d1f98f528c,
  0x90226cb3d9af2d5f830188561b90deebdd886680294152b95ebb81f430219c0249bdbdeebc9f0628b2194e0e5d5dbdefd5e78489070c9995aebcf983f900430f45c674c83e1ca0120d42b78b2d7300722c34d2c3abb3ef7d183415325d68ec3af1f408134d3aca55ae76f5e01c10252d19d26bee02b02a266c756b9d2bf440745b41a35bd5f9fc05188c2dcb432ceef9fe41d12045aea58db79bde8a0,
  0x40b315064efadb9fdfa800036523794d39eeddefd1844020d9282ae6f9cf10209402ed0c9b9e4f7e4d0001616c8f25f36dbe3c48002048ac592d99eefe2e27854ebf7ac6971fa38700490267db55abffbcb4082b8568f217b76e3e11402615bde11b4ef3c22074146b99a575edbf450008264386eb4c5db9dc32c20105ac99cb9cf7daec4d0108aa14cdd7ebe6bf0ce00511a919ecf4d5b58228a3b2acdd37769bdffde00,
  0x4259d0b88d9c777840572870b5cdf6959c088242c1e4de7e8f7bdfe109039f266521ed2ed9ee1a80089c14ec590add5def84284a2d246d98b8bd0982800364ac3c5dc7c4d0000fbc4cd78ac7fec087a721c325573dfaef452080242b21a3c26f440000715c332f6797af5f85bcc0a1425a321eb9f899c0008bb892a6eee526002448165b7dacdb79400201039737ec529ede128004091150a4bd3a1b4,
  0xec912f04dbb37e895210b2b029ec49ef8c2812c32168353cf868bc04108176d7f2cbbe7e01410064e867b176efc40ec80293ae571ab5df0fe058183693376edb9a5bcf28402a43316bcacf68f980859700952f565b79f88609244696391bb177dc131021283249ed6dfdf610a2229520bf2f3176a03e0840d205dd4b733f7d07924000a0c9b7735f7f35c440148bbefc8ee1bbdbc850911bc4b19abb707ba10,
  0x860296d2676dbea47252a160895dcf333d7247009a2b0612ed7bcfd029002839099ef7778ef86209a20a88de73df77d88a003db1e39ed7bb8f6887051a6e725ace98dbe0270982917113129efbefe02400e0b8e292eb9ef8320811203adbcdd2fe4c7204613062d1ddf1fc42383f4cd4b1ed1f3da28a00b4da9a56c3eb7865e4040a35e6c8da2410859918f6dfcf4fef6f893ff35150445b02e33ef6272,
  0x801e0e18518ee7df088080a132cefdcdd9e3c450000910d289d6ceeff00100aa36577e5caef81b3041057fd4f1a5bd02650246d635615cee9dfc0a4308d30a6d36fd62134b2ac42b9eef4defbe26388008ca147ae7b38ff0089844ce8bd597779f8860104418c85bdce6fc3b20409163723abc6ef3f780c044a18b212ecde9e0590e076557cde7b3be4372a82b49b1485cfafdf8c5f44208adb0b2b69f5f82a,
  0x101151894b739c79ef061221fe4665b98e9071dd86648d6bff66df95e90404a3762a5d373bf912432a0c5a61c7b73eef86c631a99467f465efb7e21001084853d9ecf2be41d804215a2375edddd8448908b6901577c74fdf814000871a75e8eecf67f2c8e15971656dbddd4ebe109be103867697def88a012b24721361779ebe091442912aeb3a38fb004449075d24afde79f8dfe72242a4521d5b567dfc0a,
  0x2008b43399a6bbbca1000422998a4f2cf75ebe670028a0603a6e5bb663f81e89a2012743e6e5f77ddfc2604430ccbd2d95e3def19c140901a09e9d6e7bdfc460024c2c26cc2aadecac020280d27adc9e7d130602eb3132d62edf7bf82850152e50ec5ed3dd7604017b55c7b51cb7571f88e044296ca28dbdb967091e2f8fe95cd35766112084ad84b5b4d58fc2c65254917248c7db7e12484091b8aeacedf4fc0c,
  0x184c585d56ae2df84d8c040692754e49c0dc06a04d0ad743bd7cfbc42402444bc23dbaf97bc0b97f6ba7adf53b5d5df7f5bf000467034bddd8f78091a0d29525b831befa002ab0ab2496aeb56fb7eabf5f604200b72b3715ddc3a07484225a18ce1badb7a18e44147d155b0b76f3faf76ffb8151c164ea631bbdd85c90420212aad767df244112829ff185b076044349d6af7dfbd5ffa7a7afc772580405a58f1d3f950,
  0xc189404f737171f3191a870bb89bb6a67444007e34171bb975c77cac00958a8169ced4a7f360cc1a454b26abeef0e4000188ae0eac6c6f9f78250092814addb36fcfc05013da30b96e75ccbf0170311182e9c6dd7f1140c02915d62b8b8fe47504480c31a297a20ba04024385449d2f7e7825990040ce4ef7ee1a4044a058a426e0e7130060c308ae1c2db6f7f8004158c3ec9b5d97d84c,
  0x5450dc6dc8436bf70200948a16b0f6a9882580a0a0b86a68e6ecf6c2208104b04239bbdf510822ee18dfbd5dbefbf4fd3e000a09944464cfbef608640d7764c6e75af7120380c08746c1b71786d002c681513b27a5df18002009f3ff23b6e3fffdf86420c2a4159b3b16bbdc2d80163d9483b49ee786c081c6707e25b7a36fdfc0bc81aa3eb165baef59dfc410840c191e6cf6f37f0e034168093333ae9fbdf00,
  0x8493dc0d61d6fb7fffb2304c82d16bda6e627f1408898283ab18f5b75dfc84021c1bc714b935bf7c0a11098e1a8633bdbcf2082171507c67367abbe020282eac075b39f79d1006c0c08ae4e9d8fcbf1244a801ad5573d27d478479363602f9375efbc03fe0126c6a13bc5f3df8a3a01158d2a7d6a5edebf0b44048a2d6b4e2397dc36c020911218cf360df4800422183559cb32fcd7c33840220479adbdbfd1f700,
  0x30188726e76c9752fe4680a6c4802bd9e75dbef86040c20f8a6739ff6fb0c084b4389fa76adee73f0521005420ec44ab77d80f0238183d5bcdb8f3b80012313c9cb35fbee798182a3b03fb5b26f3ffe3e2a0b0c9ac53bddcd39ee2340610e18b6aceafa7e280404854b392d6a757e70c0f8226fd4bafa73f5f80154a22a0b9babd3400181b00a2a55ed7bef8c049218cf38d9d1fe6fdf1a220163273a5d347cf9fc50,
  0x8ddf70a6752de60461009ce5252cf2ef7bf19323081954eb743eff809bc23929b5efa7027303028d0cb2b5d35f709a4a52035e9aae4ebef0a7088988d4a7b9d3b73660802e88e274356d8f0423892086741bda7e06303cc1458dd1d95685300baa99b96eb3d8de346203037d134ed77c34f8310d468e2c1cdb78bf21020b15c6d1b37cf7116022a0643aee65749f8c40448088e1c3bcef5b700,
  0x2ac110352675cbaf947398848233ae799e335d0d8a41ac7dd58db7c205015a24a35daedac33a2729a2cad9c07fc081ba561a62ccf6f72344280b3c18e0edf7dee184c80836bd173bb3df1e091828a0cd4ac767b7705b0a851686db5cf775e7df81492a5cc006d1f67eff8ff50a062ccd2ea3bebde8688a2b0836d5b1d9edc05d800ac8d8d6e41def3f0940fdc236ecdd7daafc0601248819d3699dbefe48e,
  0x43654b78353acee7ef814224587818177dbfc359490213adbd85aafc0e0c001b0d686a5ef71840193883f715cdbe1e24c900cb590e69cebeefa302c1360c85eb2eaf394c80022e2cd5666dcbeb11432952f258c7767e302128a841ae57ab945cc80a2844deaddf0ef8346fa1277fd1b9a7ef8b2109f8decdc6cacc41430c315dca2fbb7a7e060a930f4d617db37f9d71a307085c4c09d78a1b2f,
  0x222a83a75a6df3ddfc72fd00206c8749597b6709b8a050e68966d3c3902945b84ef36dd4afff87f800861a1097938cbf930028230447ac1cd6440013c18bb5fed8efc1001161cd8d35c38ef9e068040d516ed499d1bea81d021cb25dcb767778d9e448007fcd62774e5dbbc42010041a19b1d6b74c10417ca7bb2b5c8ef05440950b9b6471e402101256e1db1b1e716401c3643d33363c79f782a,
  0x1c96cc60ea1af7a0658c90930ddd34f5dfe0411068a2592ebbbbaf90840045ea3abb7b3bc30f9040a948eb271ae0d42c1662c49b6d5ce0a700140ad2ce3ffb4bf09d1240e3643cddbd1f84d5051517733b76bda18c8843807cae5735720c029042e8adb6fa75c32e040a89ce0edb1f79fe24b1ccb0a245ad36efe2b000b30a11dcdb8a030f066341ae3a779eba13719e1469a56b2beebf05c,
  0x4004b165473dbe12800009aed779dbf04c8299234a6d0cfb39c05c0011195fef4bfcdf7e8640680a8cb7fffae9f7f0370002c1ac2cb75d5d477e490a9531512b3d5ddbec1b49c1637b0d5dde57de8cc524218387a6dcf7777f01c012462015916f2efe510402222285ebb8c7c1d400f86533340eff39fe28010672246ead3bef9df805a123054d337befc23601c054d4e1dde7060287a513c9dc6de7b78d0,
  0x2ce0fea2dcaeaf2eaa5f7c11a10ba662a5779be0184a2c542847d9d7e4905092150f1d5bbcfafc008411714294c79cc0a0284824377bcdb00007490166da67793bc11600b890675dbd7de160044054666ca6e77df7a42808c855a976cdeae3cec45200283563e9ccefdfc000024f1ac5b485eefd9202310a164d6cee33f8a713122c6ee5bb5db85dfc710290d55a2405d627aff04a0048d1b72bef3f9f0c6,
  0xc0682524633376fde05871258aad5877b9e7e88bf4affdf3e351bbe7bdefdf5fbf77bfbbfa5d2195912e5e2885f9fccc1845a2273774778bc15c044aa15e6bde621100910acf2359cf7bde0206d9236c896e9e96fbf10e4207158ff74f5e4f789e401009aa6d6e6eddea8014717ca67331abdde17902866b73b2b674dbbe21104b66b0cf2eeb6b3cf4459bd281444ab8ddddf9208420692e05dd5ef6078c09333822b48f7bbd827e,
  0x4740da952cd5bddc77e0c841111144b93efbc6f904a812544a3f55fb5ed2842090362eef14fefbf7f107080a89a055ed6e2fb483abb26d19a952ff27ef7ccdf7dfdfe42001454cebeeee0a020010c699aef5f7d404aa315868b665f5e9fc0608a59642d52f78f73b0168028ce13a342effbf931008504121dd8e7dfb01c0e15c3d05ffad9ebf040c014fe58ed3a7d9df98f20a942c0cd4dc6f9f20ac0821ac3a57556bdf1fe04,
  0x60004537763102e640da7cfceca3d5beb0541502c2b9d70b7dafe0628204b8e4d5c86e6347084343467b4cee78f73c122a028ba646353bbbf124b19c8445acf55afabafea4094c2d80d56bdf630c86888a43af54ba3932809b091da9af47db028aa820db36f7b971f8d7744851b1702aeefa1c2ee39a898a6593adcafa19e20b285a51b4d39be220294b0a285763c7e2955bbee3ef8fa9bbbb9edd7ef377f,
  0x521c1a4c6373c6dfbe0a3088e85c68dcdf2fc44138a8d6b122dddeec25320448d4cd9bcedefa29249d4c2654a7bc6f5f825bdf6ad35f8b7dd1d19f9a9840ef9c34de1f00bcd11d89cadbe76a14e50156262931edc60a851b33c1accede7a2050b165c0759e77dbc04050a0d51ddc9bef708d22824d48cb47ab7e173052a8d6e11aaf77deb15fa855418ce4dea5735f8081108325a276e3ddbfdfe04,
  0x1a2a8d449766fb77b88404012cac46b47df740c030119864a5ffbdf68150cd42d1655387fb7b3e38a0150fc7f951b27bf7efdfc01602bc0b91bd5f67cff048178bb2fe667dfbdddbdf143f9083585856c5bb9fdc701622d52c1b5d6f8260c07ec66876b324274051a64786c533a6022b079c5723a79f78f00e404761dcb59967b9df82c2421677c56b9afba7a0b8001b1636c4a0d779f2c0908b82bcad76ce6f60ae,
  0x490b2478db3acbcdf832951f594ddd769edb8bfdbff242870d87d7ce87dfbf80008695f18a630ef77be020840026356dba7a80008018cac553be673b02020e85a77373deae7a10824aa705ba2b6c763f06a080da08d8d047eb7e0a06c49fb8a19cdf78170d03c74820abf79efd005b4d24d87272daf7ef806022d977652f6cff6ff70274282a26d7b3bd960e1002245c91ffdede4693f05d6462eff5773eff1c4,
  0x108b1c36f41bb8fbd8be0000113aa18d57659f3000409f160d430bdf70c004294a893bc1ee0b0280b030a873daeee74406104c1027b57b7cfd2000994152918ce7cfb938108d58ba83b5e9604c99e6e0caf5bf785f7c4502e5286936e3dcfc14020210ee2baea5f7bf0800a2308929d74fc11c00110d9b41347bbcf80c012246de8da5a788000af6295967795e1f7e82b284c318d90f4dbafbcc24,
  0x1b9e9d2f3dddfcef5ef7e7b5defeff791446745525b6f0919266d7a498bff6781ff00ed8b390167bb6ee700020713d0a3e95ef74f21a020125220daebdc26d0e0684aeb2aa35efc06cb31700473dbaabdb10fdcc6499b1d27737dc0d8464a0a7437331efc498d0a01731b93cf3bef8510a46c7c0c2c715f01afa10a79b8921e9ecb09a000992d1d80d38be5a2d976fffa7abfdfff9e9f2fb7d77f00e6930c64b9eebbe02,
  0x4a2451dd8b7ee7808882909983d9cbd905886440d72369dcfbf40400c87049a356ec3685d5a457366de6ab792cf84d80a399d39dfefcc0a0380864320f6f77e2988a0a031c877dbdbf09f402451d6b903d7bf108241051c33f66df6404a4adb6ae5b6dd71b7efc24a0aa6872c8fe3d5e7e30e4113084ff32adf01b82d951604ba277b84e10900d2376ba7aec03441732420bad84694,
  0x1201639d32dd6bd77df8401d055c609ceabf86627a034638d6e5936fe36704832e3725db9e4fdbc1c6000b3a4a5b32f9f84aa20847c654adedbe22004530cab62edca0774c0c12144cbedde616e0eb82b5452df17b781a5820bbce3447bfe1e6c704d304336ee7dfc2d110230e9cda8bbbc0df938a920ad28ecaefa0e4d0221b3a6d4be627272a48f5aeab45f99eaedb7b6a20453436a76b7894,
  0x2068795ca1cde5f7f12f600051b8651bdcedded88d5485551b14e779d77c432a98f100e1733df7f020a0feba5dd6ae973c08115dc431b4f6ef5f8340a702d3a3cf95dfcdbf7e13981429a1431ed77ae0f84605121a8da75fb834b2f7790c2adf77bdef7ebfb1e80d7eafcb3bb9af767213808109d61277b0bdf0c70e410368b6687b5f78200306166a2eeb3aea030783490c259da011c250dcadf5dc7d9a37d4,
  0x10024ae68973bafe862b04ad131df863c377f02d4c5334e6be747dfe0314452cebb317ad7cc86e0912564c3362d77dfc23240c295e8e2ee3e60304c1629425dc700c85150dbb16871eef84823f102b35ed8f66ca601002cbd0b30dff7c2e3c8125075736b6e7777d0628aa06404d5cfc0a4020a152ac317ec7f018c965e078bf57cdefc38c08d128b524ebc7db02824750b1ad19c57a2e8,
  0x42c281b72b1de75dd7bf0002ffb8331bdbbced767808af43aa7728ebb3ef67808044b0bcbc1cdb7bd7be1844080942f9b3afdfff8a10288330d1976ebd7efd206f402cb75175cb77df04604582e32353ee4bd1a62020183d14393bdfcac3c00574831bbc95fc0c83a78418fa6dedb7df955a0011d7a1ccf7fde67f06c810c9424aa7a1cdfd060251042520eafbbbb830082b2d928cb63dde3c18200a5cc4cc8f7d6f7e10,
  0x6814aa16f09badbef80294743c5b25b68f525fe8baeb15ca41ddfc164044165a84eb68e59fc4215322d42ddc6a3dbf91c1c810c97611e4d7c273f9151ecab714656cf7fa304100847d616af76ec4c80810cca9354f67ccfc24404462dc46765f6f1f45484840a0f193cd7deef1450363a42765abba5a3000a2029e66cb35d1fc18010416e46a873bb6fba0800852c4c99afa6bdeafc01d89770955f6f77be2c4,
  0x3b7135aa933a3f05728a9d192bd973cfbdf08ec002c584d745357bdefe4040894aa1b6f7cda3d8d14c103aacb935b9fc49842430a59bb1c3efc86e0c8030c82f6d6fafc51042311586c917cbe98c840401d717d6aafc068d8ad6148554daafd13efa0f46d07975beea5be0575a5e4e0aed43bbcf2aadfc1064e32169d69ef8ccc0088b28caf66c6db6d0070137f4acded3e47c5f036068489a3d9aef9b00,
  0xc80e48efadfb6e7fdffce090102cc5b831e6db8fc129f8443a61dcedefba4fb2a34c9cf52a9b9ea7c2ff0b89a1ab7613dd38e11ac8504509b765f2fe298128ae0491bd7a6c7329086a4e6487718e065c6273c8bd73d84b7c4e261591ca8bd5f718c24695b556675baba0a761f216e3c2da278d3400420392bc3ee2fe32b893004c3d6c87b680c32899a36e64cb7767d7528004828c9f7b3bc3be8a1e,
  0x61012c84d664bef1d3d8d244419f6d8bb6fc0a355c7e6c3723ddd9fbf87c03084c28fd96677be3380938826951d7ddf7f116513bc033b6bf6ef8499502b9622b19d31b21220a3b96d3659df81b9cc6f746a66b4f485a2b05834e9965b7379146a501b18cdc9de7e074d161140aef4cf835148238defc6f6bd6bfae7b1840a9361d2b1ef3d817d00b0852292e79dffbf80820000c2f6d36f79b892,
  0x206f160d62ebabd93033c20b8d84eede3ffefc5080145411b5c79df7af1000a4ab20746d3bef62c0a000d2fb0baf2f3d098489271dbb0eef6ef1059502338466bb83589008c8846e2a5cf6fdf0f640031186a3339eb7c8618015c6c83ab3ebdfc1a3883a6d6eb46abe2a7f808c08f0e136deee6fe201cb25dc63f169efafc640908139ce6c77dfc2c32a834643bb5de7ee449e059dc9576d3f7b900,
  0x2e6211caadceb7d7efc21a055932ab1daf7cf131204cb32481bce7e0b0a02ac5955117df7e4028822accb32bdb884a014182d8b45db4ebf8484242c462ddb3779dfbf05a00bc85b3db69bb79df81d0582972a45556fbde0920b4349be271ed826ce6c98d4ba26f69ddbe06d946430f32a6d737de4704002caa32736f6bf00c015ad80e7d71f89bc71969444bd7bafb4492c821adb30f644966,
  0x800831d6943dcd3f11002181e245873bdd8c0000a6544b4b79e3ebe0ae024c1625b2cb6f9199010884133295ee75fc6738000afc9c6e74fbfff8621d0667dfca58bbdf22ca4507682f5a5af39e308a0a24a2675d59fbef8a019098299665ecf7bf8674009648ad6429df53f0a002e4e8b79506bd7bc3ac0d942d0c3ada7afbefa23741089088d11a7bbe2e33c16172447dbdee7b0880a1147c4707fbe86,
  0x1211c458f60c785c9118b887e3b6f4faec874f0114e49a667bcf21262312ddc3e2d37b7dbbf829f80585392461a7ae7c1d7242111ab5e6d0e6e2a6f802a6f3fd28cbfecfd82c132c52565995bbce7f18826fbd7b85a7de9f4057794ad82cdf571ebe62bf1058073fe65b1eef45401291e312ad9f95b0b5fe400c4cd722bb7be77ef8c3082050e46cd7df5d0bf80010ed270639af773ebe399c0200a84e9c16f5df5f8c4,
  0x6d21b2b336957e23603b30c1719359f2efc6360d0c286c485b9fbe8350a90a46f1b6a5ee8c1900128a0a96af372bfff125124c160f4aadb1c2659d58d34872557e26fb4032b6985e1c9cede1db50263135759627d709e8002c2a4aa09d7d91921111139261fdc8f9f8630818a0c230edbbddfc6891097262ed96bebf02522308316ad36bef9f86c9892372993da5decef8476006dc26aa1e9bbce0ae,
  0x5409fed0abdbb7ec800006242e8d869f79e0280004de1d93b6bf103249cc37b77fff7b90020228b1a21dcf3ee1d3f8214aa0b41532e61886c7402acbe377bb5fc3a45618c684adfef7eee09282a459ef695bb5d9e00d091345124b75bb7df055b22e539b24e6f7dd165b4069d3d64797b9846441682b851dc1dfbf014ea062de63c79b2237981b295a5a172fbf0372085322cda7775126,
  0x429d2a25d57afc0e021900aa8951cbea0eb99168d596b51795ef82c8825a1a2d1e77f6ffd70600890d45c5496b3e700e09488a549b6efb3c80702115bd4f70dcebbbe0e281052376d45dee79a0d80606617369d5cdef2e4383d0d223b452f7dabf90e7f05ef2e9760fb3f140120803c5a6c7cfefc180d02086656794fdf04881054bba59ad5ef9f8168b0a18c24b4f7d3123001c056851ddbbbf826,
  0xac06b9adc76b96fc0ee04090031d5dbd2f7f0ac111cd343b4af4f59f0a0980d02a13bdebaf63040560bab49b5dbc3cfa045c91462874665afe35fec7330a522ff4befbde08319c3098eb8cf773e82d4e94c84fdd298ccc23f934906d5b0574e1fc4b9a112608afcdb52b6afb0211258ac6b377befb80a488de86294bc7556fb6be1cb8020ad7bbeebf84d9079886cd6b9d9f79f0af09028eed8b5bf62debf82c,
  0x1741a4ceba637d726fef4401010d42b9bbb99511511266363667c7c08063835d867e2d6fa14d2a04dfe64b3d9cdbe095520c92b8aaebd83f0c770485a0537b617d867208428e2da75bcef6864fe482d6b1c87ddeaf76c35000118655336b06efc1514132aa2567407be05d421225c8d99e3b97ff951004103a26ba0e7c73f0c401fa4820f77dd6150a05481249ceeddf898918c90af1f7376f3887e,
  0x800a88856eb75f1080024c22b041ccb0a4005a2e355ecf04140000f3293aef8d7c46e000244b92e5a9b68df115002c244c334dd6f622800408c664b8eedea2118096c29cd9770edbefc2cb8d0018bfdafcdfb228109800d2cd73b1ef020a020e5def4ef2defc342902295f1497f9fff0412771b9345b867f0a38d46530775d9e7b7e5ff080860a2528f1de5c11c035a56274faf7c18,
  0x12ee3e2cef2739df770a44a52eded79b47d2fc0bf838049eb62ef677b7cfdf801b90b564ba6c0bdefd20803721c1f1a996f7bf7e210002c9521b799fdbe01143060299b95ef2167085f0a52d5cd6def6f966024215031a61d7a7e161800389f582d9eeb086703686b36d65d45be03a600c48df5b89f8fc8380840d80a2f72d3db1c06826e9aaef97aef30422836245b972f2fbd8a3e10cd40ba712bdee7de26c,
  0xf288fbc95d95eb14df9e006360ff45eefb898229c478c46e36ef429f8405916edb334f3ddc94c002886adb59aef805be6b69db402f57df366082d5c10b9fbb5ecf7e091100029d2574d1f80a140094f33ad9fbddfbf80b6221a0a5ad39d4fe02090be1de92c56bc80989b1226b812f2fbc234341a42ea69977e847045b22e169a99e57c16780019536f989cefc263c0788a911f6f8fdf1f4,
  0x212180286738bdfc0c40115cab8e9b25efbf0c82106f90576bdcf1d7e27019426ce987faedecc30008017dcab5c5eedfb4329102d47186eb77d3e1424831b5f6113d7df221f23ad36d9aababe3e100012abaa78b3de7bfe0b000470070e7b73df23278d80dcaacfbb2cfb1870b00846959acefb1fc61c4800a9f91b731cf7e31c4487362612eedb836d610935acc9b7babaf099adcf7309b5ad373cf7812,
  0x108927b36b192df739230249f5306e1dfbdf01990034dacb975dd6bf7aab9ecd42ac5cd0b2f13cf9e4419026b4d9f2bf9d0958a95102f1b18977d0c8985e13d278f7f038dcbebbbf7ff3ace39dee7aeff01251ab0bdd5e779f7c4136e300b5328a497202d0d148672f4f3f7f2a00b635a961f8977bdc07840ba1a4ca0ddbbdf8c4001412575638af485000a8f10ea69918e11e202bac4a8ebd51ea394,
  0x9012eaa5a59d3bbc8be9d0d992a6bb6bb3a3701f8382131ad6e71bf7d0c44482ad24b509f0c8080d0770b6eeedc77401fa04850ad4bcdc4cf98046e488c7b2c90dc00438d152abae38ca2ca07e221697af7425c840ad20b37b72f2df22f001884804dd78bf811d313039a54179ef7e57964819cfe3ed86fb917b568021078c6e0f8f77d90700810812332edf5b7c92080aa1590b4d45bebe03e,
  0x1a2b269b043957bf100ca8e1a5735b09f0d1c80b5b4b0e7aee6ef89b5e3283cd9c15e9b7af8d1fc034a22c7175b29ef4366ed81512239dde4690fb602160e2a36acd7703b44108798d9b763ab1224188c989a6b59c7e200481ad521acc5ef62bdbf92322459f28765ee1022018daa4eb9ae73c220a4194a2c89d9b76c245c55a51633349dd71fcb85814d1033777ff7c814068f8fcd1d5b6d3c276,
  0x181226465b3273552aa8171af8c05bddf69e51030c29eaeb69beb7fe715144a24ae290b25619fb13e3e2a2b221bbffff8d140d0141667557efff07eb8422d4c0bf3c365efefc2963ae9a57bc7779fffbf8fa401540c6695bbeeef4c655001440edb9fd3cddcfc420018242a35bddf3aa2c48252810d6dbc36efc4bd12b2aa244ee6eafdbf88b1024283225add6fc2c410a06a11d6d2c602a018931b80e55d6f7df7f7e26a,
  0x10294d356b44b5bd805a4085b123a35c7efbe0a9059090b6ea35d777f08b8851821d4d4dffa7f11b448e78b12d50f9e308289a043ee57dfaf7812c8303e11676e97424e0240e50ac86b9eefe228d401299c31afbf3f810e0182e1eaa57de8ff130460eccaf295edfe0b575d61050e37de1be948732962ba95fbdbf2a930400d935b4edac06db408402350dbbba9cc2473ab21bfce056fd1a,
  0xa272a78672b6ccf6fe33f488af92b0773277c63c13a0e728df970f7b77c14ff58017e15a9cbaf0599fe04016c32754fbb381dc0000b8a4ae8af469e3202d33779b76d3d8a605081ed0593ff8be058d2559a89aac6e81b90908b402ed77bee82122b108d66673ebe048089aa72a668bd7be93d1424055460daebafbb91b82088ae159d673b7a5512104502dd467c57e71218283138dd515afc26e,
  0x435cfb18cc974d7e5aed90360659da6a6f7df80780551684adcc7bdeec11a01280a5972daf43f8d1c26685d13daaddcb6e0ac06006d1ad7bb53b5e81403a993162dacdafbc0021c3829bbfeaed7bc64b051c90abb3eee6f9817406a647aa7af1ecf029001013936deebafc55a96075d098d5ef7ddf0215041421bb69bbef9106032c06aaea6ef300784fca0342c3bef075230ee15b81aabb8a2,
  0x161585629659ee56500c010c10d3487fbffd86592252052e8cc3bffd05d8b0262c9eb94eeef04741011a85bb569ceecfe82821b43113b6f1bd57bb00030693916fbb77a7df7ea11282210bf7bd90fe1176419bc5a3aecbb9f7ffdf862d0a87d1d26f73b6bbf04820a8f0a0bff6757ef802249771968d39ecbf8520950b9a5aa666777efc0e104f68898eee9de7b143c00d6804d96dd76f849cabae8a32d691ec12,
  0x20c72002dbdf73bf44d41c18d70f598dbb7c64a70032b069499b006a0cc577e0a2d79cfbb603561635226db16fbdf7e0260c349896b8ddbda7c1a808e250be76eab36227a8309657fb9dcf8fbe018186c6c317a2adf3e7f019839b842f16af3aefef885968200dda3adddb31a3da888c2da3dbbd5f019a242054bd6a37b01ec4a14e0ca19dcbd74fc22381e8a9a5cb9c7b05b001519259acd71efc422,
  0x40e18decb6edef601202a2431adaa4ff9f892428a1d8052db3dbf012c2f858b1ad6e6ef7befa0593146e187639ddbc7ef096005731ce174bd7df5f990a0024592b378d8fdf88c0058c20c34f73d3d7092099316a44d97bbfbf12822350345a7ffbd3a0d4c40a54636b7798bafc0404a996c31ad50b47f0961009058b521f0f3c022005f0806d8f7577dbf01eae0ade14defadcef9bf82218125a8b5d5addf2fff7816,
  0xa516194178f7bf57e2a07583842801e5fc55a810993ad35d785f629000c5484cd96cd6782261583c53ece3b3efbc2a1108d12874f575af80b7cbc28ddad47adf8050c89d213197ade601820200036b7637775fc0810c3042de9ba5df2c0b022b0d079eecbb2efe00611330c6fbace72c638213017996edcf6fdfc1a4254b112cbeab6b7f10009ab3c42d5f1ce6e3009e2009cd35bb1f70c6,
  0x4862c535b695f8f84300167ca92eaf51bbf5c2228ec62085daddbde7e2102530686bdcaee7afe051116c591a4dfaf7ddf7cf0940028f0a6a76dffd9da188041018885deb7b69fc04100b18e42ee439efb43003030e92d1b0cfdfc627cc30349a207defb08a3e26898c76d9fb8fd0a865068a517a97bcafc12841b92a8d89a5efdfbfbf14c11437e54f55fdefff0c4102a2277634ac167fa002ae1323b48f1dfbf8c2,
  0xe108228ddec5d7e804216b059949a6be7e860b42001bb7182df7c0011f54148d5d8f73f62c4025a913bb6ee9bd7e36834533649bde17cac4420d064e4bae7b33b7efe001273be4b35a935f5f8058a0e216bac1dc5c5d588c282135f747bd914480ff7230af5cefbbf6fe12304283a2e93ed97bbc1880021328aca2f5ebc890109a30b2835fb1efdc58005009a5a3bb17ebf010472096a193bbbb7f18a,
  0x24229512e25bbbdccf780e28b4b23e9ae72e66fca8f346d0248f3b9f7df1f22417ff49e33b2c7df6fe03f4288aa25196a8befa21f640ae1daf19b6f5df7b94290a24989e98f3cf83cd7881acb0cc6bbdbc86efaebecf677f777e3fee5f75fdfdfed5482ecc64dd1d7e50c000056692daedbbf68329592ee259eab8d22608d41b99692dbb9c3d100522500aeb6ccf3f510005728fe3ab6577afa02010973707561f5fc30,
  0x7fd5b50af6af5997eabedbe01212525d93992f71b64078420372add13fc46202c4264da6f9977b82690b7050a8fddbec7dfc450843a745cdf0b7b4098acb2282937fbb9fffbc6bf50215c439676a98efe06c207d268997b656fbe12334b60743fd0dec5fcf802098323cf336dbcdf81b02214d8842ef5b8f61b9a9142546b825599e56f5f16810ad4d4ed3677777f82270c3cc4ccfc716de78a3d9818dbb4c399e5f97f0,
  0x14282d6ab156d72f064fb68ac51dc1fdcddf5f80d902c12663af6b5ea069009c2241ce6af79176006c3188e9bbb7038695812ac6e16dd1f0514011a2356d8375f824109006865ebd7f130900c5995dc77f6f678020148225466c36e23708a081337731d7ae7e0484131c44f5b6de37ef8908c0e318a8b5f6df7e015242402d5debdef942a608688b2064e7def01129842cc2eafa66fc4ce,
  0x220130dca3a65ddb45754200211a8b4ddebf81ee028b6cd116517befbc05021010c9ddacb45fc5641053dda9f576ff264172048649531cdf5dedfc08024826d9599b6a673f4146c350fe9b81eb7f822214184e14f4fa913408d1a84b372bdff3f7111969ab112de2f5defe0b8c88bf82f4357ffbf08866086cfb9edd5f0f3e3124a010dc8572d33bf85488bc37fc85ac5f7316bfd8015c138847b7bd8a2,
  0x12010a3bb5b76675d80e008ba0bd2ee7bee611a00291532dada6fafc61e0c05061de3a67bde11a00326243449ef7bbf8142a409c049bb67a9fbf8155005c6d18cb17deee264048118425cb779efe122d0122a1b6fb8d9fbf83c200bc794cc9bceedbdfc17bfa800044ed413c2a80e6bac8a27399bcef05fa04109ae1cdd60cedce13e8041883d73ded77ee3f81b802330b15b356b6ae298316e8a26f157ff6ec46e,
  0xe32911b46f376f7e7c2011e0b22beb89f6fe28569b238e92fd5ffee15753b2359c32530ef7828e9080545ab037fbd3fd9b424265183c97defe24001824a0bbbe590181124b05b2db36befe0990a2c0100eebb5ebe0481141a85da3bd763231c01703675edefb4461048ce717956b70fca434324eb06d2eeef95450e4a9cb853aebdddc3ecc28102a92d636d7d1468410600e9d63430,
  0x50e1790baabf8f7df8d601c0a30d2dede4f60c2247281339b66ebe88908c4e2654cb7377833010246643bb265defbe0a8040058a5120f21bef085822047b76da248280b525a53bb79eb050ae35fc8db69baddef0631821911b3598b2ef147eb481c4962d5f7f6fca8f12268b095d9bb3ebba2290402722b2bc5efa24301a19fd2454ddddf7c43da0cb015b0b67bbe21c8108a9945b36d47c82,
  0x44d18b68d770f886821082193b4de5f819e124c49b2771b3f84605351646d96f55ba20002b0c25519b69f78c1c226b191a8ba3abcf57d162045030a4cad7e7be813002cfd194ceb5b93f7120000ae5944b7377de78151142846559d77ddef871811150a26b8abf3bb139801306e359ba95bef30a0c4f988597ae69dfc09020d0c6a6db37c02516883b455977fb6904d014a8f18574cd767c04,
  0x888a115399f56a1d0824e1cd3a6a599df7de11402ab589d5773bbeb9c69060a7584af763bc650f83519fbc5ba266f72c4902083874b673bbcfbe210212d5ace9925d3d8c0014318664eac56f272c0582890da29df739ec40f60935c8762bbaf7f04944c50635546cd85af6628ec4d1561a7d8239cc1055838e7e51adc02da69dbcbfee824c0068c78b23d5def6c4842451f4bf99ffde6a20,
  0xa2a852e24ba5bbf09806a6821476af77de6fdfc93440c1a4789a73597dddf7c3940091a10294df2e86200d09db8a6efb79bbed060018828657abf77befe1bf84a27f6a36bedd2e9bf160010a15e3534eb05cc01068b6a85cd84bdda228001028c76e26efbf108040548d4d9cfb73d81020108195f6d1fbf1d1900514301d2b9c8289211691096cd3defbfc58cc0854dbf934ff3a1fcc2528404b213b39f830,
  0x22e54168364ca7e04044026323377a6dfbf6228106c660f65db72f8e4e3c408000ed70bdefc423c0060338d48df6773bec45001b8e15ba8ababde1b3e00012002aea73bf884048122b64aade587d037c881631cd531dea79bf7200240e0f7151efafdc0bc3042dcc5776d8ecdb7f03a0c2056a2a18030000026cae3bd5c82404933489a59a5b8fc03d109e4de3253b1a6f884010954c85773d78fbc48,
  0x2850bbc928ebff5debe050fed1327591e7d7be165a10c6cb0d5a73cbf788aa0596dcd69dedc9bf80eb424ba9c694eb37e419dc1360ccaeecfbbf248d5821051b8d5bf139f0016a0a26736d3ee23541aa01e399cc7c7f00022026b7664e6d90054b0ac554b9c59c05042a18b16e9ceeef80b3848282324c73de2df9003088baa676dbcd74df0282076f8d6eeada57c81405016446913eefaf7e806,
  0x30b01aa4d6365a78f88b802831088c62d3bef20e688906258d97cf784d9086648c8ceda7d8f21764081b1b65b3e1a05014d134d63ccecfde11605086975b35a838752481610a9766471f7e4c70820589564f0bc4115498a85b6acf76b888a0096555398b5a7df7c28c40c923ad16d6cf37e07d208928163a6ede7e0db2133c595270991efbc041414ca4783de7e7ebe2888a9072c6dab7dcb3f82be,
  0xa94ab594a77ddef012c0284c41a5c6cf0113009a341679ef7202a1278a294b2fafbf458c0811b2f84fb4e3b3efc176ca48cb4487766f7a0968c412d359b8aeebe011202888b8b5e6edf8098cd01c2c0b5e778cd250258132131f6261220d8d54573ea0ce529c58d68eebbdf4f004821cac81577de7bf88f690362768d33d7773409b1e0cd2b5a5beb9efe1416c49286aad29dfc50,
  0x401a2e26c1defbdfe0980414192a5b6671e40efc00610549cb79ddd9f9280210a6658eab5deef84a4b1c7458dcb59377d86a2873f0e454dd9d3edf88d4c40820cb2ae78f7134e8e000b968bdf6df2fc1aa20346c7db427def8342c0c1160d15e6fdf600d64a06dab326bdb824102889b5b46a57dc040a14c81888d3b76c0b4061c11f82fbd9fedfafc0a93009a634ae6edc099082b8b146ae52f3f80e,
  0x51cc6114e8b7b6bd8562d0412bd67e3bfe2fe32e080d881606baeeddefc4480042866d019cfdfc08900a482d9ffabdf7df00e12154263266f4f7df28a402a50e136cd74ee228302070a1b6c5bbda19a04021b948ec78d73ba03058a5ae896c26f631c0b460727fff6b5e816c68501254bd36ede3cac5290905a1decdc5e445cb9bb48d71ddbf808c500462cecb767820c00d90334eb666e76fc0a,
  0x85801a5ece5bae7e4c28885a526e76dd79c48b0301301db7bebe3341422d895e253fcdc247126032b5d75e38fc4b187cfecad42ec6ebe314d08f6e99e6adb9b018835811ad7f55c7d649680c036542dce6f1c92fc242c3609643eed6f5f7f90082aac996c66d9f63000014e384632f1bb9fbf808f95a15099a69f9fc4a012024634534f601700f4864c4c9def3e2880041c31c676d7797e02,
  0x286e4481ed327fffdc518080c41a6c6e4cfcde2cc00a1288d77edd73d1567a041151c89b6662bdec704008aa1c54767aecaf710009203424adbdeedbc01c264017ad5cb2d7e01204a4046b79b33cf7bbe054100c47822deb7f16348322d267aec76f21e3c10920e36a4476d7086021ed1637d8fa379b808041570c59bb7157304810a102c6e9513bdc1512d4645571ae60fc2408257ac4ccebdc3ec0c,
  0x417cf933074f77378081e9d71bba9db247fa70040e58cc9dc7bcbc0400015152a7bbc315f27066033e41698edb9dfc518461a1836ec3bbbb22411024062ade17bf3d16620814a74b2b3cddec7e18848e04d491b6a3e5e89804242dc0d9ba179f7c200acc80ad3372f997f089c1622314ae157bf2b196a89617d2abc6defc16024212a6beaffee050c1120cdac91bb2b3de9ee2100150e8285dce44346,
  0x170ae2ea9a5d05c87842287526557a3bd9218102b86b6f7e625008485322bcd1fbc2886c312003bf6f3bf89400003839332b79def0b152d601ad56db9ce7cfdf9c0089832c5b3b9f90b2c00062a8308b777af6358024858421ba927b3e01009c33869a736ce6be2d000c4c8506874f7be000f8c842b46bdebd99408d44032a5795fc430088b450efb7f5c8ef80426765c3265ddcc9f7e08,
  0x10abba68ad9a0ee1a66815534748eddafb79701dd57854a7f99fda7d18600c82d12c6eb3dccf08c42920f20e676c73efb200b00b91ac6b29dffbf0dc44008b889afec46fdfc61373c22e51b5cfdedf82b7e36d70ef9eb7fbdf9d7deeefee0f9039f3d99eebef425baa8973e733b77bd6eb7abef090aad18669d6f7823a0707555846ea53e06b484aaaaa6d38e13e2600144a454ba5f2b7e5278235819af5463daf348,
  0x90524ff6246ebcdf884c41071a770ade2fbc64c3496a2d8a9db787affe43790846dd779dc7d5df8080cdde50dc59eee7a0200242918546efbec83b9c841618ef1dd1a361098965a5da39dffd85643830a370c44e7df7be13628e1fa9b1dddbbdf863219374cb68d27b5ec0cda4784dde66adbdd112d813fe99059e71ef77036fcd3552aab7aefc0db81231b8d34f7befb07883a0414496e776efa02,
  0x1e0b40316b9279e9e420808582e7373f9e04e204a5d0cdfef2af69f811808b10b91fefeffaf82e2c3a2a23770a7bbbffbf820916d137f53096d64831158975b49679cfc0eb6939e01acb4d3dffcb9f8028250b74d75483bf896401137115b75d771e02c002ca414ec6f67c7d80404a014297076be483582800a55aca7bafffe7f3301029426cddabcef704e84024102ded2dbf845c7220d6c958176fc12,
  0x4b131092ce97b92f7119863892a9a6e9b6fde14285f1752df53a7aecf8147032b03c44be7af7b020c07245e21f3b9bc2740033f04993c72f7f0ac4a0883557066befdf0250a52284e2cc7ceeef04ea22688a9cba33cbf0561081b0d64537737e0520918986493396fafc14716309c85bed5fc619d2a94494e58747af47c17420e2564c0bff3cefc0d40450b4d40dffcdfbe19b8810eb8b84a9df7cf37fe26e,
  0x82843062c473e9104d102622575535fbf230083f48417af57c19140791639cddff73f4adeb514648e983f1dee75f86b0e421925c767b8bf9140450a415bbb32d78fc1949002cb2e38dbcf8d0746c7b559f7f6f6dffefbfefbddfafe0846c6a039bdf8fdf82d608a061977f97dc8499447ab9660dddcafdf08800913cccdabb65bebff968800882c565736639d8878c3b18a2b46ebaf87e25802a412946ba1daff04e,
  0xc11578071ffef80b850451518c7f7be2f80f40b004eb3cfebedbe23744001347768dfdee009de122373bd7f83bf8cb22644b6a1dd3d0f7a237148a9a74a03c9efe28a2087214726f67bdf8cf1740d4b39d16eafdc530412aab0b757ce7d829942a60902e476740da00428733b5ab775681bf44421d11345df4df383022c005969cde77cde320e02aa503bd2ee5be253c2225196b75fd8fbef804,
  0x156008245eeb9f7f190810564dc366e9e4a8c00028306b6d83eaf7a12861a076c3b9d93cedf8588002944d8e46fd7de8b30ed660b445f78ee867f882a6320721bef008c03139fd1c3a57b4e77b09148800d0f476f981402888968cd5ed3dc31000163680cb31f5bde1141e3c10cd711518c008288562e6e6ee3f79290008d2886731ede8344059911385cef55e8768170147a783d6b1f9fc0a,
  0x2ba72bf187bb236e2065a84b2253a0eed7e2888e4c2433770bcddf8c8004022ca615a7cef24022570df06d7f59af7b460221115a94d23def439fc0c1cec86d8b6c0ec330000189828ebe9bf7898020646cd44375f5f8740388c56659adecf1fc49cb0a8ce3a64777cbefe0400560d136b474ed9c0a09020643ba52bc7cc0c2400259597c7ba9f29209841ac95a3aef3fff13308808c51656e55deefe570,
  0x9acb95d64d99ef9e8305849e9a99effdef8fef8a5f0281134876bd5f57e13414454a49cacc9ee24002999a4c715d3973f0c49045903d5d759afe547800315c898ef9df7b211092069bd7bad37eef0c0ec018e9898aecf56ddb0123602da4a3a767b9c02375ef3a3decf7dd79fdff799ebbfa822242d6b63eeec2d798115931312bbb7e21e00b44da7ddb9f67d5fc0000a2209d135aa7fca8c04a255d1526be368a0,
  0x88c2891909bdef3d81a62e0e16975d078ffff82a2568a52072f3dd7b6220081a269dbad31f77ee0508c694c199df779eec2ba1247b2b9efc775d4ff8440010140f33feadf60880063a26259d7a73efc07bb410b96cfdbb978fdf8a09a9a923699295b9fc4c4556578d982f7757f81271b0984b6ce6ebe6388692497a47bae75df09c01a932a50d2f9a2302bf99a285deae85a6052843e2dd7568f7f13ba,
  0x7000aebff897765f3f6ce8852b0144d6b0742390242c8c4b65ddedb187024260699742ba70102330d925d59aef9fc372cb6a84927a676f9ec5805044c197766e17bbe98571a5e377dce373b7605c0041d255655a7e3e48c010962e196dfbbef7fe031088b9a48feabdbf8621832a123828dbf246b190a5b7672eeec77c02010422c6ecbfceff8561896ed4fbb9e77f6fbeeffd5dbefc141257589deeee7cbc14,
  0x838367da0b6fcdcf86589096cc573390df3e121422b0ed25a37bbeee054000d451d0cec6f9fc25802231374539d37bf7810440458552d68639f7f0c8508a16b5c77a51d0cb2023a00164afefbe3934082442dd233ef6fc1cb2ce11735e6457fe03362850a48d39768f9f81707a0124da5ce1fc15044e544036e375f7efc15891201b54fd7ebb7de3852512412a7d31bf7fd0c4809684b438f33fbfc0a,
  0x282ae1ba4b40b8a206034b45647b9fdfebf99480221ceb70acef7be7e1a80000925db62b7bc9e80801090d2473539eb425020563a25259eecdfbe28804121645821dcc77f0a658947276a435bde7ce0a0312241932bb6716fc45000a80a51c8cf3ae13d184110a29b8e7befc22110ca6826237b1fff491c104221934ab6c739f01b7195ca7262feffd6fff7d1432769045b56ee5be9b871331344c9cce43c0d4,
  0x5756e7d36d5fe7ddaf7e7dfaeebf820e814c5a3775f2c40018d550a53817f12488751b508ddeb622cce90df9957c66b436f7be80cac54608db35bec07c4031d4b17a5ed28108ed64bac9c8dd97f0548022928cf3293b6c250605a843555bed3df711801e554827585bcfbf3804a814a6a79dc73385c06131634d633bbfff81b00234a48915bbfb5fe0804017313d2d5dfbe26c011305287396577f146,
  0x100d3e936b8e62bb80c042c7682966f63f783402005e9989f39d77954df1766b9ddea7bb1fdffe0b25c518775376d9ed9fc13a9328d6b321b977a110dd539d31437bbde6006d4e446781efdfdbbdf8b7f57f234e23525a7debe098015812dd6a7b77b806da8120090867bdf7a7969000139b1e98daf3f785410a441886ba3b77e8c6c08e6ae85a62cdbec650425305910f6eef0e59198a5ea4858ef6eec46e,
  0x2b08b31f1b74b682df84022cb869b7beb7e19b3a4c3416bad47e030549ac1511e773fdef7f8360085528d4b1c7fbde06608a89319672f67b9f81205215619b9779f774260043cfc22e6dfaf9bf03185ed619b55def4fbe136209dc85a48bd75826e23901595bb2e6de7ef82d5884b892b86c78ef8f99f2ab85437b4cadef7c06807ab06aa893b97edfc15140ce009dbf61f87e0ce208a19acacfce79fc15e,
  0xe150e720ff777bcfc37f3405f00c69e0ff7bf468c5e3e7f1296ec7774e4d30015882c0ba3d9befc51046cd3bca399b5de429180e3c4e58e96f798441d29ec39b0df4fb7f88f102f15872d9b66cfbf0c43001b04c155f3eff1470062d4a22a1de7efd85880103827a71d9ceff06b208280db1b5afba8d400884df38bbb2ee9e0104441166663ad33efc0400d718ec4b66bd77d8004a3271aca63c77ba3f84a,
  0x1381205cb741b5ddbc0702a928571b252bbe06a8000868ddb335778176d1811ca715be320982885089069d7e492006082e6dc337cf72844a466a062f1bb99f18263001aa0ab2bbac8c3e8a6a4896e6f79f4b7f84a85156aa959d79384b3090c2168def475ffc2d0901667df176db57dc47b21c58142cdddef7beb02022a191e18db3177e0a674b103a2d963cbb7b0c6500c0676c3747f1a4,
  0x13db086b3aebb6b77b1c3c73c423caf71dbdeee2bedd2146c2c597727077e4b300428108b3ebabaf80f441ab5e29adf0eef3e0e20110049658a97a312820aa8b471469b7851880495c5195eee6dedb00204810235abcf80320020198947b3bd10e00018b1d6c6dcebbf24b20060a35071bcddf871919a29561ddedcdedb7f95080ac10e9a1b777df401d018828a9b6d6ff5f7bfc1619a12bae633dcefe3f2eb8,
  0x80284a988ebb87326624a925a5c6cd7704c2000bf484f354f7df7c14c805a497fd5b6b3d00090fe1a40bdbce742bc49c0f032e571df7b834690ac2785679aeff838c0d42a6a6fe9bb7ebcc51b40a830837bfcbeefca8e120908bb574e93e5da22c11b405855edc2f7df923e050d08a2ebcb763809ef1982265ff637ade1c3d08ae8b63ab5dddbbafb897e8209014906f3babf3e41d8765d765d356b71ee02,
  0xc0321d8956bbedf43fa0221a1a29acde3eeddfc0211048171a23cd8064000b21459eedcf91b9f88302469932d2be08e46078181ef5a9bdf6fe0880f123395b97bef0a02064da54d0b6778f7c05c0a612285754ebef5f8a2d584c8bfe1bb4b5f7bb80920c1333b74c6dfbf0eea40470209adf7efbf0441418113475cefb41a40812a8a9a38df5dad3ec3bf30953afadee7bf0a0203d4a24a9a5df7c10,
  0xa328b19b138bd9d15821d1789fbeb762f7de23045220a73dd4de005c449090760b7b77861a0544ac5943c4f844648a2a82cecdeef3e8024e2abbc4ed38baee803474541a25ddb96c95c0c2c152b581cdedafe246074a188b9d62cc8ccaa84449e5b8ebe7e41000532dd82dbbb7e0110228cb66cb7f37e388d25a8a10d315bad14208251a2c1b35cf3aef91020ac0d6ad4de7af01e6,
  0x2a201a3737a677e80f1aaa15dde79da5fbbe5268210019ba4bcb9f2d6a822410565b15f3e10b0160d2198a83b8a4089822c6da8bbdf6fc0199670cb959913f0cf01cc8986d3da6dbf89544816e6b28b6bddedf87c6f6d0e435c877377f0c500d2a18c735aea77e2878a06bc135daf3f0a2001140b72ae7c05f110e0fcb27bccba446cac490af7f1ef3bd4f40208490d6ceb36abe99ed0,
  0x134bcc4caa6dbaf004805c9805556ffbdc83031c22a5e37f12bf163aa1bfae0f749b77fbfbd55fff29252cb36ab7b3ba04024380594b3d75fb6563273eb2a9ead17339f1ad700420c228f54bbb981ca605042866ef3e8fc2602202294e5f90a51801096d8f1d8faf80128040b81ddddf7efca508500cadb139b57f7c21ed560b861dd6af6fb2d8d7781d892dd4f7a4064cd3126dadc527efc18,
  0x448948a346753e8614169b741cb5ebb96fc1340a1419736bdaff8e118a000c2de9d97b9035c9430f32d4c49f5efc26322a1cdd35889fbfbc12085212416d9e79dfc5405422d42639663dfc0107084d036ddd6e06e2c10c2d574d3177e7e0868828236e3dcf2af2dbb7f45383326b5f7fb9ee02c01451e3bddfa964fe05c57d69d6ac998af7bff55bfefffc9b592ef1ab0bb83e8288059456df5d71906,
  0x82476e4ad66ee5fc1090c99d77cd8be6f7df111a24dba460b3afd8606abe9d1b88353e7f08488006ca7533bbe7a800020dd12ddbb46f7bfa0d4b1e09763197bdddeef89450c131bbe2edcefbce04aa1ab0ee525d9d3fe20956862f182dbbafbdc0b101a1b0d5313dbe8164022c3b7b4eb0f510e6205736bec9dd7aba78a00200b4ffdb6d937ffc1db850b14ae41babceec847ec0d01acb41fbbba5fbf892,
  0x2010848e773b6e3c1b41814b15913afe45f06de0a414c528765b787e117e0430f09d3754ee9d146e002d91b5b2e92f6f980820802f33699b9ef9020004315958c4ef1edfc0433c2af267759deebf70881780137c7f9bda583042621b4d97e79bbf84c056062707cd5bd3ea4a655caf8db929777afce3c5960a127e58a7b9767fbf825d0dce2b5235d6e7a101c18cb8edd49aafbbdfc16001090b4d2ebdae406,
  0x44a56c977c76bd9f3818488802d3d7bb6bf8d1aa114fd3ba6de3ecfb0b1850420ab3a570cf7d7e24ae330e36f31bffae96dff10403240b4eb6bdfa839c0ea82921c5e5cfc466060b094ecef36a79df008156949c9d61ebf2adff01e10bbd8a8cd7bf0922484c9f456e3bd71361d6016cce65b5f6ee1340080a1a3056b3efb1b400222a11dccaedd9df0ac0554134a4ef67d8fc1b2442272b75d898fde568,
  0x3843b26753bdbecbdf1fc7e4030d661acbef1ef08203658c97ae6e3b0fe623514130c93afafcb04004c02a251d639fde22c0911003735b392fc652040053d5daab3b0cc822423706fce9bbafe0a00100a50d55f6e3ebf622033c236e395dfb7ff80a748296664ecd2ef763342300e96d24313bcfd5f832229a69b58db5a7c2ffb0412416b0c8d3de9c8880051616b63a7b85ff846109112ccbdcdb2ebdf00c,
  0x3928f964c4dd9f0c40904b2b2b56e739dfc020502c338295d7e18811326294d79aeeb4f7c02687632e164c97ddc32004458ac57a6c8f865802508891929ff7f1cb323060648f7737b7628e04b205599376f5d7b951a810490da3dac75efe234c80a231be6e53b7b7f05761ac4055b8f68d7fc32000314ffbb9796fae629c22a8a246c3eeeb7cbf0a89052103632756cd01022c84935d89c6f7ffe07d6,
  0x802961251cbbac27083211065f6deb93f285910cae4b061bbbcefc830d0508e2a59d7a6ff021008c0758ff378c45c82162c314f57cd8a238b03db4d9862defdb8242645265487570ffdfbe22e40a46796ad17aebb618900c1492a80f739e30e559502ab1dd85befe03a45030306edc367f02ebac0ec456a2f5be26f80251302e33e1df3e620f08126f74676f35fe22c61009593d17b6b9d0c2,
  0xb0a0a5b17c76ce894aa5a56e360b6fdff2f97e4c2bf6e27bc1f5b6fc44e054550daf2ef5ec1355280234e14630ccb80a2eea4771037800308aab056bbeb82b8817cb729239bafb97c00cc365451ae3f5fbcc34b1552989aeeaf9f708b34346c62dc39edef2003870722f4ce9a6464c1b2c11334eca79f4081187c2678cb37bcfe1014e2c945b55bbc77b810835182b1a1bdfaef428,
  0x4ba8b02238bba79fd10504548a98c3b636f04b2851cf7b3aef1f17e8749a1c4b1e76ff66fbc0465260a42e6e3afc50283917686636ded38370050a9182f666ec0d9c026d0b586a3abc4dc33a939a302df7758ce3062c2458b7d47defc0724a448721176fbd7cfe065cd8a464d6ebc97b7e42cd6a2c71cdabdede73f239bb2a28909763d1cbf9efc20ee33c8af6b69c8db1b3781a36cbbdc8f84ad,
  0x6c116a2a9ee731fbf0773127306919bbc9dfd814f0c1385d9db3279ce7833010c88a0dd9b7c7df12662aa9c2da60eedd5f89282023cc0b5c77edf3f392226a2ce0cc6fea754493a107a51ddbd9f023ba2454e6d37af0fc0e75eb64d65bf9fb9f6facefb3afe60908a22bb3966a436c24662073d5a4d681284311a01d6cfdbca0bb4020a1974b1cee01dd20921b16dadb77f7b03e69180699addb9ebe31de,
  0x71065d8b44cf6f7a31da00a42698aceab6f10c275f03dfb74e777a3c211c50c2175ade7cf641384215ac5324be39f70032622659ba77b3db6050984408cf6692f7ce05d101c41bccf659d89904c2217ee3763b9d80000198446c576ef9f2130c2250c1a5a79a222024f2c72ac960cf863810848e1b6e6c7def0128209b243ddb6d9805cb00d54273637defe0ddfa005210a5cedcef75ef00e,
  0x6054b62176c73aa0226ed51f252ed6bcbefd18740600a0d9b635fc214205c2a6ed767906e78b0335a84f5cbff012c6681127bc7b37f111eb3312723ef9fbef952fecda9953b66ffcfb7f96fc940c0956b9696dbbe224022246796bb758f7ee0004821916b578fdfb11269002b1aa5efd51593390016a5f73cddfbab6aef1a042e48bb7297c63900464167f451f8998098106672d197dd216,
  0x948d455acef6f6113a6283dcdcf5df717f9c1844ba366c73a4f859340da52eb79edee7e7fff10805589375bd73dd866040052a669b59ae70ccc055034243bb7797e05000808e3b5b8f3bee8082521c916f34ee3eec22262aa52c5f977ddeecb27a0221208335babeff2c10080b0e16db2e4faf90081b033b366bbd8bde28e071140ad043dafbbf185c003302974e7d01a0050eeaf4e65ee3746,
  0x10b155c91defbe6719a189241cb572b27ddd0260420c757dad9cef97b1100a0ac09cabb78bdbec30014416b4b7a2dd4dd8010033062028ddfbc28c50cb0a4bbbba5f9d650c0773c5dc5565ffb90c9e0390bcb952aadbdf422662af2e7e8faef3bdbdd9efd7ebbf81f9c7309cdd87df08b8800afd8db3336d8bef831d2061723ccb234698019312b722dd5b26408974a3647196f79e068081482b2b5f4f9f80e6,
  0x65440d10c1deedf03708162dbb2c5b7389d8aa7988a66b2ef6f9f024a900438af5e75d03ce000129f2f7bb7a2aac64d208d4b753e1571c0d2cc176eb57dede19a2b042a8f399893f04d05608a66bc475b0141868a195992ef7dfb8088c947468353ca70c88dcbfa726757ae0f82e1a9659abb5aedc09106859c88d73acf92ba0ac3686f4b1bcf1dfbf0eb8cb09a4aae775c7a3fac,
  0xb0a4f26d1e1fd83ce1582bcd1eddefd0040428897b96e2f5f3906d4030983c5eeb9be01636a4847a6b95bef790206d008c32d75afbefc108580f7b722ddedefc0751a4aedeeec5529efe32ebca4fd74f17b3da6dd89bba169b38131bb657c07d32431f653db5c3bfc0880921195ee51d3f7f000468bb7531fed7f75f40091a440558ddbbef885d4080957f4fbd2fc4288820aa73b34eb7814,
  0x22c865b3a6b774bf44998a10ec9b73f6dbbf1505028e5b38c337bdc0d1b2e15f4facf37baf8cce64fd2236faef771e0ff6018d3054fb3a7bb940b9d54d213fe9d3f6df3c06f860daadb5b6fb5bea1fc141d0e562171ded04dfae4950a73b74dffabf1fb52448562d43555df28628ecb96d5b3abf7b01ad454c08e74ed27407a84b440f3a791f0938112ea69d27b88efe0690297821aed7aef7bf034,
  0x563b252797373ee7145a10841a266f662f218240528cd8a39cc792826c27dbd3f5ecb5bb7f3e582b07f1bceedf7b05bc0140562b1e3ea45308eb5234706fcef9afa2ed12aedc1daecb812161b41266f339f3e7c068a1026a07a73ba7e2be641688899b5bcfff00dcc456c085abbbbbf05145410546931d53f00166141b6ad377ef63f19588336b3a8f73be5f86059948322ed6bddebc04,
  0x40126c931528a95890098db867779c84a90413559db93ef77c808c41a45af5a68fddf80836128492ad66b772d18224a8cca0b476cf87cf21bba46962bc6e5f4053040040e4f7afe0008190cb942ecdfff9fc140106d8a4a599ddcbe0a00a98d25974ef3758f832018da96f4a76eaf25e16b1910960f56a2afbf12b3c0096cea2de9f904a91775510d4736edcdddf406769220db9b6cfb8fc8,
  0xf4b0b128dc73db1a8065cd42ef929dbf3e5160a5483232db7daeb7a58d8023340496e99ef24c2e4069099dddad9c0cefa2059220dd0befbe1adb021f606333b6b378fc258093922cb9373bc3eff08c00a49653aaf5f0e91ba001231772c19c6f77c1938115d8936d0f777f20581c6b7a392f79f0f4a09084f095a5a69cc2e94e870458eede0dc310e21f5607462b7efc0d1280947af5a9dcf3f0a6,
  0x122964fc36bcd8290113322cb15dbef6fd88a201b00a2dd13d6fef8e10a2125c157eebb27c4380492218bc5b7077f09b00298098a667bdc9d7f030d2c129ac10f37be7e12a17410acd6dbda5e4218993965fb885b77e043503e0e229f3c14920008626b9db56bf120350849b556e77adf8308052c940ec632bbdcf40808209e958363de2c3840bd209974b78fbc4c95c406d48a6eb4fca8e,
  0x3ecba4c775f7c101da3cd728d76e9d8edf3858f79551b8e1ccdbe063457a42577fa5bdbf3e184e043e8da5a37ddcfbc1b6a008ad6c6f3a62fe24e764123689b76ea30055052d408373f816c02c636cdea6f7403807288a5b59f9e52598b20d2c8a4b3ce507932638372d83e27e88c4ccfbdb5f703b6eff09ffc000c84de0ae99df42d0038a063712d3f7b7d128212812c676fad76bf068,
  0x14058c43fe3dedeff002c129ea35736e786af5ed2063baea273b6c505025120cd946d2cbe77e06a202849ccf56df1f89128935a852e63675e033e10d264b9b4cb77c19202120c62de9def419538510b285bb3efdf0c230c56406ddb23718573450841961a6f763e0930e383625ebaea282618526939cf5ef9de9556f9434c268f639bbad3f0162640895737d75efc291c2a23a12cd9e7ef826,
  0x10700a918a76f7df92250616f4559baef7cafad5fe4184315714ede74000112b296bd3173d064442045467297adf9e4cf328a00a98335e99358010144a64786befc91c04240b04ba899dbbf8b43844923dd6b8fbf7a4a6400987ff2b5c27bbe16240e34e902675f6612120a4126738d5eefb1c80d40424dd93bdeeb9f8004ed5311b90ef85f80c00af12db3d7339de7df78247097232b93b5e7cfafc18,
  0xc1085652ab89ddbf96712950489947a7ac37cfc282b4208d2bfe4dfc2cc203103212b73dd3de0e6346a26a37512f70193002ec5d52e53ef14f00a95220e6dbb3e003779ac6b338d3deefe2958b09550bcb3dc084522182bdadae7580681218a56736efff5c498c8c403c175d7b7702381906196b579797c9080610c46cceefc098111803431d9f6f6f8a0050501b0174edef7c68e,
  0xd0f358428653df0b651c04318b4e36edf4aacfde237d5a54c0ff7e07fa4a1286d2ff70ea865a1448907756a1ec50405564cec5d5cbee7c21092d4a89cd9a8f7c05a4ef452d051ddbbc6361086d0056875dedef3c34e8670725b7edd9bbd3f04c007a1b2352bff7a88778838542a6b875d5fbcab8244a82a66d59b7efc1c318562c88c36e3e2080d102ad0e78d7f7e5cc0a0841d9585d37cfe40,
  0x503850b38f95f3f41856baffe6a1fb6dff5ffec7eedd7f29a131a7ddf5e79ef03db0010444ad5bba30b4d141928f19db6e0880860850e33fb3d7f01970494999cb697ef380a1022c95da4617b6f02020a054e5a3bbdf7df8766052413e5578dd3dffc3374122a83a2b5179e1f8fca800c608c773bb81f56ec3220e527bd6fca8804b52f225b475f7e04d4866dc48bb6775d3e02a016d5d40d9e78fdf00,
  0x80b8565fbdba4f212958f84a65eda7d68b00808a29670b71ebbe8c1e5028d668c6dcfd84600808e07aa3bdde9bf8dc8844794e962e6cbdbffc636011053b46d393fcf7f0320819d37322b1e7be912886463fa7faedc16532758c3fd47aee7dd8166f47cbecfeefcfebbfefbcf775cffc2082a8f63925a424e30aa6bdddef65f5de5f71a010a87b9a57b46f445808835e1316ef7ee0dbda03e90b9bd7ef137fe834,
  0x1a1059a12cbd6fbf57bd6bfc05945349b2cbebf10d20b24bec63e6c1e0c3d013bed727bb8e80c10c0152a4773e2bcdd1637d54a5b87cfa4d346307a677a75eddf60820a0ac31ea76bec7ec26e26406c6033b997e109edc91fccbfcb77dfc0ffc49102b16e9ee7bce0604610b6cb15de5f7ef818741d465bb971727f880100b92c9656b4f9fbf32065048ab56aa77e595200090599376e35f3f00,
  0x464a466158eb6adfb10a180bc116ed777db17f598886354c5db4d73f00488024034ceef7e044a018acd59b9ec81412114a8768f2cf5e3b8fbc5a82b90e6edfbdf8400c52336452f2efde042c6d0a895c4f5fbf0143030c0364cbeef0a044026129d5af77c8a0f010706761c737b919061d7001aac73def2510224118a9c773cf52501d05930dd52b6f9f0e11040a72f1cad6688ee,
  0x79c30dad3cfe9bbdf0e7fb89810ad83b6ad8fc2048c4b85475b0e9ddf6487526cb47351d779ce2148126ad9d83ae7de3400222163abad2f96024d45acd0eb2d6f36fc319a4201c73da969019fc6d387e3396db708b4401b188be337b67b80d0aa46486fcb26ef93a2ae1aad4e6ff8ff3debb47fdfbff405091df9aa5f9f8058249a0d5b3453e34c008110d9aac3b9f788316184b0bb3d8bef420,
  0x1d2432b29559aebaf0f59c058829436aeedf6009284f02133aeddf3c582f583247ff8ddef9fc02844d94561879ef701561d99098b0cef7c05064eb245a44dbce18b2d000316a33bbbb72ab5f945017dcb6c79f7b820a39225fd9e26efd0508028dd3233d5e5e680310516c056b91be0e0500a421a736abee16128022898e57b3bdb823a05d162eaacc66934304014a2eeeef9f79457f,
  0x8ad2d35dff9f04c12a0c405857b9bdf693c04329cc7636dbaf5e07e508184cd5cf0daf88cc7b5cab279b77bf7bc422a3944af43625d28716061614e39ccf009848d27b4b76f96eefb82fda304426a1b4965e0e4b0030ab42c1dd8e0ba645a4871fbc37d2ae1e46249b4bd757bdee306b4051c6927bb4efb13afc2d22340d59d7bcbf7e76fa0d0924aad5c9d79c00d190c14a535d7a7e1ebc,
  0x18185dd2a9fcb78e01644093106c139f7bd40a141541429599e9f3228104cab401bbfdbcc2601153908ce19b6140f162a19b37a6fdaf211c4212a556d28bf5d96d80082c866d548bc4ca3daff3e965c76d76775dbbf80003718ee9b8f7805e4a0c0c68a26e7df7bbc82984506c4ae9f6e7bbf24a410814b4e337dded140620aadb09cab7dcf2581412310ed33aedfbf90342d0345c0a2ed9f950,
  0x15246a684b43f984c010923155789fbf046152404a49e7973f168414211a669b9397a8911a02408edab657e1581d64b1f4154bbb3ebf0cd9088718196de9df5e1c20004a05676675dbd83e0c45059a4ed3678fc50f6041a236feeaa828688a0db2d7076f8bc4904801b2dd395b1f3c461220905c4db95ad6002891e0a7bb4e9f5981bc00137776b6b4cefd804eee4758d4aedea7126,
  0x254416d617cff9dffefdc21243d540cf877defb83479268897472abc000231b64e696973abafc1fdaf6650ed173fee7fde4a3112a81aa89f7fbc5600c1ac811b6c2f7f081005ac744d2ff8f844866e071649acf7efbacbad08006d693c7cf773f051b04524a4ddcb6f8febc375221285d378feef97e0b73f208cba35f1dd91fb803c0cd38d67dcdeebbc1300540ecb9c4ce6f7bbe88c047049bb59dbd59cbf846,
  0x232544985cbafc9fbf84021302dbd6682edf7e06f31884892cbcf27bbd01e10725aad3b2769943f3240490b2eda73defde000000485bacedcde980de6118241a553afb10480547148badf3cfbf8a9c575c908eecf3b1e01a99d250b8dcdba377e28094249831c3eef79ef78160000c506765d7b9fc620482bed85ccedae3092100aa766aa0f6dbf7c0682c511438c5b9e789a020558163229cefbdc0c,
  0xd800a8cfee67673bf05024505b6bb5c9b9afc858246112e52dba71eb818100451e3f9c7bdffe0de00824d1250ce7ee582f35c032c4e5e5cee0587a81483acbddc91f8480506ca5b2bd6e37093841963287375bdc816ce483d590fb7fe77b37200b1715b5d6595ea04db4d5d8acf33553c9fb41e7488e593adb9b7cb010078ebc5b77dff7ec06843414cb4ac5b73f0c6b019356b78d5f7dfea03e,
  0x80622bb5eeeee9d92c22006486f277cf95f7c0f028013f20d72edefdec07002035496c7bb769ef839c40382588bdeeed77bf81bc38604e9b95ecfb9e0480ab169c996db7b73e0110b012d30ddcee77cf80ec02b0a1a66dcbaf7a16e20c0edfacaeeb83e01680ad3a35af319bf85620006bb5268ebffafc10c52cc95b593b5f78fcb621b049d2a62fecfbf064802513dd9b35cbcfe0102020e4348b9bfcefdc06,
  0x802441caee2e7b44c40c07b648565cd80128a1a165dc9cbec20311043596eeecfefbf05e7c515f26b5fdfdafbff74c60a428c2699edbef7ab6322d0135a4bededb6fd8430908241a47d7d3f0c94066e4accd7877c8270002012cdbeb7ce7f60155311b3b56dc7d2dfcaebd8d4824b0b169ef7af838db6a12cae4e5cc1f81b89401c11badccbf7de0ab7b194b5f1d5af3fbf23c1382666d899d1ef7f00,
  0xe0062edafaa63ee7e4438888a7f973d76760bf320f852d9b26d8f7ee968c48602d2d45abde6fc044268ac8d7b63ddf4de002028187f32ccf7ef7f02848081073deb33bfbc4bc0022240dddb677b37dc1400024ab4edd776e7bb80a03445c77169bbbbdcc82c8a049674ea71a7d6fe140b088b69a66d5e001c21b856a646cfaec2400f0449952e6e8bbf0b7af809098a3e16f3b95fe0060181084e9ddc00,
  0x3200ed36eccf7a2df8878804808b26bb8ebfa55da6a053083b16efe6bf419708049cd85cefefbd0192844042dae1eebdefe03c04020e3f6d5fb577e08e02514eb9bd88d6f1f80c07087de70ceffe6cfc43e6403206b37b5c6fc81de20a2c49c9e3abef7782fc090144e529cee4dbf2840815610edb75bbcbf04c90935b94a6f4e7dba50840459ab451776bf786d9800548b9764b63bbec2363cf00e45bff6df6abdb7df,
  0x40ce2255b8df5fb144013403afcd393ebe0a516824261377db7bb8901400b083b25badbf7af955a104279e3735df7e5c0cc0c538666774fbdbe117c4c9a11cda65f794302014adca8e8e7735f2930a412037527ed7ce43190c2c251647f6f3f601c9201d44aefefb5f7e045c142116d37e79600206366b4d87b5e7d00bc10876acb35b9f7bfe3f03151a70ee2ca3997bde23904554bd736edff8be09e,
  0x241fd9c07eed3bbb7f0b00541559a365abd3f088101585b2b4ac27afe81020f051376f61ef3a03611641494e6f7772f0989927172b159777df0148262c9748af65609b460c4ef37ddeaff3fbf0014071539f77ecd483627aff1089da77b1722f200496ffc3d71d3bbbfbe0891fafeefbdf5aeef7780716a81db212bb8d5f805080b65611fb77043040429b6ccd7a39cfbf05e1002136e3e75dbef5f01e,
  0x30192b6cdcb75af3e0990100d799c94b9def7848604111b6975af0f09fc080008445d67b5ec19d0804162d505e7f7c184006c2ed9c679d915904885a1b0a6dee79e43ac0617a8dae3753dcbf06d08020127b3b78eefb00f0050608961eb9ddd8002584ad0e535d8600117326b73bb8b6c47211288458dcbb19fe000053ea1ef6eff2fc0b808828d1af95bbbc7f7e0830159b53163adbd9c0c,
  0x1881b964f1f7b9c1190802d6f61d73e7ee248112759dedadecf6009a0af3351a6ef67c9efc4622d38da6da1dbfedc97c7df0d05b9627cf3e61e1034712a9d367b1f6ff008882bca1773edbdef806604210ab9975e95fbdf603caa292c1c6187eef83e83c2a45eab3f6f2fd81e9a8d00c372abb6ee4018a3159a2d9b8febe3c03e227bc9491736c6c75002c22b1dd4efbe008763026678dfa73ef897c,
  0x80244b3a6cddc39f7f25b121414eca3b63ecf127030343a3876bbab7def29702519ed6cbdb6dd862430502bef4f72f757be18010211daa27cfeedf1394c6956db5185d9c400b042650cd736c278932864cbe3eb576b99fa3210018be5fd5617bf7d2b5548259618b7a773b7f1002098266c98f9e6fc430088c66d6b2c2bfbe56a800a426e5dae797dc402048665a2c16e77ade1462a02026c781a7ddfb00,
  0x103d99ede5ce763f104b21e86684df7dffbc1428cb816fa899a7dca25980985d2d576dda8600000b01fc36e3a880c188d9b2dd37b8210f00ae7e4fb49e6dd7ddfc2000086a34bf4ff7cfe408486a7ad5f6cf1def4e53efc8006b0666db4bdd4025e54a02f8b3ffbde49340066a0a13eb36d7e040803519d63aacd9bc7c29c089c569237b53bee7d8cc9a0dedc5d168abfb084102652490eeef8fbaf00,
  0x1874a4162f2ebf3df2b40d3098e291cf7b7e413445737358327dbfdfd0c38449549eace76db8fc2060005947256eefad00028b042b4d328fb0fc160311d77373d9b7597f70200006eb06cdbd5de5f0c8002415173eb74eff67020428e78d93c75f1be18021040a32ae2b7ddfbd948011046446ef08b2c82045b14c1bdb74777f1440e3512b75932bcef7d62503464d4515baddb24f00480167f6a59dd3ddfc336,
  0x6108982cbbbbbee3e120c02c4571bab677ed080404826e145a79ef8f0048531d2336edb137c408024682318f3fffefae50000184b4aa541b9fc9a0028c655cead5e3f9e020a1364e90ef5bdf9f7be1cd8802124336b1f76b80cc1e9668568e9d7dde21b26a5762e46bb5f5fbf19018c9b2c0cdde7df21c62a5bfc1e4dcd57dc2cc04892b8e8e077ed0c0840142054e9c17f0000088b1cb79e3ac6568,
  0x71fa9d6bcb72eedf1f75e4e484ac9719f5b5e3e6fa00086488ab75a18efbd18b3402336646b1d9bdf008a4c3712b5b170f05820a0584e699af4f59207238914f5bcdbea2871705f732a3bc1e8608a14ae314f5d81ea1600e39b8dfb3e7505828042a5b4cb3a9bc020135f28bfc6bfbeeffbf81fe444643b165a9eabbffd0010064c466a4b797c0068960b7dc5adb2dde781014620a8ab1e9f9f2838,
  0x713e05770cb732e00102158c8cb7779f7ae044d31485e954410ca015b0b6cfb1df903160af13b25693ee828821214586cdbcef400820469ac41778d8440b955e5437aaaf677c2a612ec80a1db7bd20784041a4b59a6aefb7a010021e651c29b398009345248b2707c8d8f69105434cd7f3ad7131703c7f8d58cf5e6fc71f8b0a53a9d35bf5ebe1fdf93064e86a5a4aee23a4,
  0x8080d18dbd9b34f777e05e440a22cad68efbd6f8c5878508619f79cf73835e04119042739c7bffe2c8c460307691ddfa82b0ec6d25563e5eeee7dbfef5ebd04e11b125bb5ee70597b083a0ce5ba5a57e3179925822f1977ddd5fc4664415a089776b9b65e0a43c4c98e1322fbdf7c7411c8d4428aae8f7f2a0a440d67a3b95f75b7c0119c52096e8f4df78fa450ad360d56c7fbe5cfe060818432303a3eb77e236,
  0x104451c53babf7b9014414496ba4abdfb84302291620cb18f037b203094f635cbbbceef38089244e3455a4ba1e7dc11dc5691529c87ecf20161d285d568bbfee0200882073616cef77408c1a0628270e3b978f94804244763cefab7beb964d0a210b51e5db73e67f002405526c176bdf5f8520ae0491b9734fafbe2226582497a5e87cdf7f042100087236e7e3f7bdf067028064d93bb6de77675c24,
  0x3581822bedd7af3b13622011ea198eba9f40db490c27c530d67cee5cb044325051d03cf2969010524345b67af6407092c2c9763383cfdf880121230b0533ebe45be32e0d0f4d0acd5fc43f578093e7cbbb8f79c48820311b38edf9cf585da9ec62cd8b1dbcf4f8b4426201a9653ad5f7e38ca0dc219585dacd3f84c1433252ed854f677c1c0dac2d793c3ba6fb81944c02b3e4d3ebef4556,
  0x40c9f15b0e5c0138840aa2af4eebd707a6c08c913546a9bbcbe159d5422443e6f6ef70c01414842f6ad6f6ef8378b511b0aea8d7dbafe082b0471935b2d87783f18810cc556efd379e07669d0328b3e7466f9427000a01646d32f4ef4c130025298d359b376e00820087d2d97a3cf39e0800a90826396dacb1be0424260b25d6339cf780002010d33398b7b61cfcb348a36add773e7026,
  0x1048062b085baf7ee0c12005928316d7defc2b329d151659d7dde788a36141a8a313f7bc8ab084a7a602e6eefafe0e01008450d6c71f85b8ea98175f336b73982fe21a4e4db1738b26dbc19a123199408e3377b9880108dc551b4c35df83800905c2d8bb5976f605898f1b88f4abaf7d71fa04483590e65bafcd9ebf8008212ba5b3d1d96ddf7c10d21b789a2dae978c280d21084c69dcf7cfb814,
  0x2110270b06b76445200151529edbbbb8816680dfa0cc5aeef05abde0a04b88ee5bccdcc5385a31f164e4bff779eaabff7450711369ed5f5d3cd12014a2579c6fb8dc52a4801709acedbcbed7c29420b1a92abb7ae73421cb0355a64c26e87bfe8ec4243d8e79ab8c78088c2612a67676ef405e93b8c4bd57ff3dbc882418761b4b47dff360e3802041d3abbc6f88e958c8c54c1b449fe,
  0x3045b4a0ad677763de417010327cfab5eb7cdfc184070701b3578c3fd090210286c59a9cb35067014ac4c558cfaf5058d620048a86fbbdf50ce50c295a998eed5d7a1381a0978192bcddafbc0e08045e14e0f1efbf138810082cb71c77d7afe067431b2ae4dee3da9b150282c15859b951dbef82610128834d85baabde9a3f00326405b3bd9191a6542c4baf16c9cedf5f82db902b115abd83dfbe2b8,
  0x4150355b3db6ecf3c12001888d2b699ddf702480216cd65356b48e0540092387283979de7c9486c2d89572eb4edd780821a68d74d70f73ff82007c4c41673be6bbe08100360e6b0f5e7bec02080052c6e7ebb3bdf0b08835461daeec1e7ef624ec413654d0dad73def5f0601815194aecefcf9f14c0c21c42672cf5f7cf82dfa6412b15a65f767d0301e2068835d56a485e04099c6ba57721fa0ce,
  0x22110b245bb72d3f270e1560a34f0d9b7df14002c5a90da572bcffc46d3002d945d6ddeb78428200896b35d539e053c9016269bb7f7b1c7e98601220a5cce1eefd20d4482262c61eee01a1a4809d5ab9779e5f81e308952a5dde6d67d8337809732ae99da77707c104541acba57b63db81f471c48a4efdca2fb040380967f62a7df7def4aaa00800ab1a91ef5711600015057199be7bdfc786,
  0x20c285ec683afd9eef88a64069b12973eebc220401442e0e6c77bbef02f084240fe5af77b737710900a10220b5ce3dfdc565c85c8d2e0b17df1f9aa3a20c8a1b3f75d7d0781cd8a3528dbb6debccfca30000a166975e1bbbf038880b454b3a34f93e587d49481b48ae96dff7ff951ff120ed532697876ee5802008057cd67d73def02c800929096debccc6604049265643559cb82c84157612a3775a7af846,
  0x50001587b133df3855a80000aad197c5faffdfc0671070c8cae77baefc28c0a86413cce4f77451e056a8416515efee6fbf8604c32a74cd3667790c701070e483d6dce7f10400bc546caebafab3f498202222b6a7671e78e5246114305f76d77deed86000206c0b9db597bc5e0208020b6329aa6cf90a660163448de7bbdd6c49110582b898771d4fe20902e84c8ecec7b62df1c808a4c02b56c90552,
  0xfa840571971dbdf3f045464680ed6ec379fc5624309501955695f08c025610c9ba51fa7df1260000185b5dcd6c7cdf84c2010d45febc9d5ce7e00a030a688d6f91c147000071b85dabadbb11001cd2f5b9d297bcc8640012c1852cddef3ca80208eaa2ecf3fadecdfd11008046e2af7cb24c2c8606a2916563b5deefac0c05036e0b631bdbdf600ac120b276375a55ef900c3016d2bc9afbaf820,
  0x1303894e2ed3d1b0400810928f5acb679fc711413017bc63bcf7ee4cbf564018dc6b346fc4129c579d579d0fff7c2ec040b118cc63d5b9dd8030611e3fabd47b4fe25f2200288eb3e79ddefc1c780320dd5e65bbf7f01961035670dd6e377adc241885b98cecaabef819ea442b0c739d3ae7bdf932302490b52c99957ca88801f43416eeed684644a1420e26fbb1e8000048c6a298f62df864,
  0x1004e5a19b4dd6f0200680489c5b8c6f947017842eca865dbbb5f86f04021034ab56ba7e193b0c8a833972beb9270318fb78d5a79d5df7c1cffc21050f0db5e769312c9f647045aee77c9a2209e215d87a6ffd8a210a50a27669e566be0a860a448c343ccefbfc085449f1528ed5f6f60900685102693cf3c3810980e24b2bb727d784c02b8aa24ad74d4dfffcdaa2893523689d743b7bf858,
  0x1411d16acbb9e7f1a4243b159a4e72775e7f110a50491b19ded73e0b0011423765265f763c4b0b721451caccf3bf6c0146119b31b5353f0b5804001585361eb7d42b050034596fa3c77df782f40d0902f3766bbcf9e2230215a6e72c6cf6ffb11f622961a567cfbafcef9f918228514415b673dbf782c941029bfceb3dc3e782284079b33624eecfbf3011194833b1e87c7703c86429285c5f5e6d7864,
  0x20c8c495b99f5e3f15c5330c8896ab9dbec53a748993b94b7b3deef315c00249d6b5cdbfefd8af124a9ac1d72eabda784849c60a457935b5f014886059c72ec8dfc01e0448d88d70faf8521224a30c6e9c79cbf844a0b21a489ddcee76f8000812667273157e0dc07a28aafcf9bef1f81c2498313c83d6f6fe33092c91954ef493e0f80870b55158aeefd401080a48aba5b677bd7e08,
  0x124886ca1fffb39737c20000508c3057f2fbb8ba084c42aa4852cf82c02004006beb37db0c10514ca94276cfb35bca004908e68b6754cfbec2702880bbd4cdabdeef9565c3a462b135f5b6eef141e249cd2155dfac2c0290932996e70ee301d33baa833bd4fbe1388a8c0ae30cbf3f4151525208a3b95ad1efc504168412b8d3a3c022484ad340ac3cf7808ac4610ac9237bbe54c,
  0x910ba38ed3e7af676070042052dfde2abde3f7f00011906499db9bc9bf18c614a144bd277dbe626a08028ce5a43d67e19ec118225fbf1e31fc09c004215d938c65ce7f180040284cacb7bb877a0d80a41321b0eda5c3dfc1c004776c6132eddaab97a01004cc0cedb4b79582f92b1836bcb7a7ee29320211548ce98befc07000084931dd7fba9f091b810898d77a97d0100f338366e35e85fdf85ae,
  0x28b115d6bad4f47d880405601b75b342fdc0e110304c79a731deefd022301c81b2b7bcee7e099941511641ed7abe3a0180c20baa9d3def40bd8b42fa97c69b3e7d9f840202572433fdb7c5f7c4d80a25b1c05b0afa23bf00296ab13f5d99e02680de5f0d71b2daddfb12094a1456aebb7c9e4bc0050086943bdb6ee9df77ca7884a090a1f8edbdeddf260429a8d8a235777b7c2e0581188c993a0f7a0ec,
  0x5871d6cac3ee070048d5c57157be056ff9028019a5d89e78fafe400211b3dc7436e6ee420004766fa5a0f3ccc337e02461ad6b762766f91600006e01c5befaf052818c5fec7ef7bbdd8fc7f5f8400686e6e5bb5fb998dcc1802a27539b5af7644307044185eaab79f912c00ca22c2b1a3a3d50201478a9326d775ef7c3eb8c02c55134d777e6fa054608936b676aba5df3e03c0d13c2b24c96bbcfc4da,
  0x8486accaeeda59f9f240412558b8c57207770314621b9d9db5772903408c1c65ac2fad0328974a1315bdaf6f82921018197a76d47afc0410c789b036b85c8b593429412659ffd9f2032a09916d17ff2eb67e0b1144095171957dee62300a10d493b5a17dde985b0010b75ee78b6cfdbff0400a092c935d36d7d7c1000424d396b93b0fb02c02084141cd75dede0150029d0695cb39bbda854,
  0x22b3488338e68bf65913382df7559b6f33e44c017320290e957f60dc84e40a1ac6f5f77c1c70608b334a23e37e1202380c34674baab84c024082959422793f03e0a48a3249972f7cfba444205a2b304e1bddf4118243353278a33ec0b65828746e35b3eb7881000b095a6779bbdf741c794704a84b71ede7c4602144c963b5dcb746420001022458766c40e00475a554a7d5eef1096,
  0x1448a508cce6fbf28b00e7415c6f6b6ed7f02b8074bc496d3dfdadfb2c6c0050e30b73bee1f44660a0253489b96b850c025284aea9bcdcd3de060001085d3cbbd73c18c1200a1b5272848ce2202a858b4db730efc090b1cc494b7767bc1053e689fdee77affee65fe7fa4b146f052b6bbecbdf809133d7330ff9b36d9202b0b05374bfb737b84e3f90d090b46edb1e198ec232e4aa67ee7feab3f8,
  0x4430486a9ddaee79e49c002a2683766c6edbd48260006a7218cede6f7d05b8049845874acb87dfc0f234840e56c1ebcf7de3093242944761bc3def188ca1a62362e9e77c19020409736639ed7ace1301181a29374b9d76fc15981155323a9eee9bc31903881091664f709c0022b2173a9fbf3ec0a310a8d45c04f36fbb7e2a4000a131de5f6ec7daf3f12a01213432e5b9b405600c89a86d7173ee904c,
  0x1c9045906e8dbafb7df880800864361db56f0f7f8010ae2a2d6bbb767e09a004a88d8e4f7b797f0080960927669eec77dc0402902a0d6319dbdbc89a014924853554c7cf6859c01a1249ace5c697ef8c5018868b0d302bbdede7e0400062827295585ee238108a227657ad7de7e240080a04a4adf87d8c260600a480b65b0efe00110130dc752a74df7f2570002aa161419bbf5fc1500452cc338efbdcb37c84,
  0x5c2bbcdb0a3eaeec608b034f19379af1c2844414143375613df2b08152a21107baf4fbc5881860765b3f3e5d71f8a202246152d66dbf2d865ca0e885e1b7779ffb9a310100dc36136f6c3dee0dc420d4c88d2dbd9f4b1642a051315a626e07e2580524874c36f7dd79102064c5e99dda57cfa29800440c2167179dacf0c12624a665cd9649f8900aa4e21ea0fbaa88fc8203468cc8ceb367bcd16,
  0x20a6882cc736ddee3ef8216baecd6e5b5aba8ee15f0203fc6f7ac8b7e51bcffc0be77a5470d7fdf0214f168ac87772eefa08418459287cd6ddb5fe105680352d3eeb1d483445ea95b129765efc048a80a0d462d699ef80a569bc9b12d612d443832e65951ad9bfdc763f924f3cac5c38f3e7b8cf3f5040609457a9b650400cf6f3419d675dd9fd786f4e1151132b71dae13c23a25232427ab074f6f1a8,
  0x21323925fb5eb4d1fc6101081a1d562aeb7e827511164b53b7a9f49837c81268625a3b3a3e009425cd797eebaafbf79fff37f120369445ba1df8220212b049aad7dbb86384809f1f5ae5ed70df80c82492a8e992b6be1f4fd0840d2158a9c3c3f7e0404c1058b6a3db7e80014d086c763b25dbf450a41418cb6aef79df7d14062291559b7797f9f983c0c754d51b766defbef07882028f3d2fe753dbbf03a,
  0xbd04e5023f7bbfbefb8ad6de1194036eb32d9ebc6b1aabaf298796da6d79ceaa452362fa26d99e691125b46226d4a7bbc7f44da02948f5af7dfbd0c14803f82357723d4ab364909a90d13e73bf151206154d9717477fa906050bcb29dd26df6fbd11dc4218eef6a6b8ebdfb1180c3d3fbf8adbde7d40c010ac526fb3abef4f11b24e0af1a325c6e7bbf7e13312aa0ae64bec5db9db804173811c5ec3df7900,
  0x9034f09cd6bf72da8ec5e5859de6b7cd7e5f3fe7fff10528126176fdd7ef11700b9ad85fab3b0fdeef821051df50f3a7eeddf3e5701119532ad5593b7e3f030250156266cbade8fbd081828e90b66dfb1bd946050a8c9ad316e5ba8919060986d975a6eefdfc090c7d9934dad9dde9ebc246a1491af1db66f1e7d84b8e3c851d8b9d63e7e0d70024b10949ab3bb720202904d399aa6f7cc4ec02eca769a8eb2e2c8,
  0x4109ab8b23579f6016114d55ebe3f12f9fff0c623228497639c57e3f004011410da36d77cf90e4410c02d3a1e4df706d0085050a45ee71bf907080d49f88bcecbab860090482c6736f7bb50200bf452b9b84eb9f3050420d93649af03ba2e08378b6952a6f1ffbc0a651922a2ebb4bd7ff0668a12103eae4dfbdf091069294d365bb6a7f224d009b02936fbedd9f83040a18ce6a3cee7710e,
  0x314159c53df7c10481e93e6daf9ccf7a0b80a276030b58cef0002d2e06b9763af7582e00604ed86b67d66ec7f2310114565295acceefafd080104886db8ce1f5e0460030ebeab1cfc837800a25a1f6aaebdb8c4b080291d9258fd7b7b010b0515d2c6eb37b5bfc4dc08201dd30e6dd17bc88a5804b2978e5edefbc2700086c4e1daba2e6702e041188aeeef75bffe28b400c105bba4aeebc67d7f170,
  0x8c8276d8bae76e5cf0300018a19cbabf37db8430623388ed63b9bfa12034b0547ceb71ef3dc45090666349cb1ef8f0481824765682d6ddf6e500a28051627bdb6cdf063c0141679b6b3698eec1b6000001ab40a77b6c25cc88004b74ee6dee884a210b091c9da9f1f425001024ad3c4ca3efe4c02821dbb6da350bdbff1204025014b5d63bd7b9700a016c60b1c9bf570641886a36eb6b1be9fb252,
  0x1c0e4a9c5aeaebc7d7cfc8580e3a913a3c8f6ddf83303631d8b4cfcb8781ba01e80ae7f6776373def8540e46d211b96bfe5ff3f82a04a10158aaeadf7bf0b4842326a83d4dd7af88c3ca106a1cdb7bbbebc20b416d9ac6acecef9f7a0902168259a231dbe836636194c0ee2fc791330323562ac75bfeaf711908406b1a70b3defc8c78450a018bfa3dbe09c0a018b424e9b1be048a8518d9317a77b010,
  0x12d447dd9a23178618b1b39498f7bede16604089655ae9ce69e7b0370308f6b30b9bd963184c53d67719adcdfdece324010828929cbae6ba7c23405110361ab2e3edef0537005108856773ba3d91c00aa9a0958bcf5dd0670114044bab6715ebc17c2a045ccf2b3ef7b8320818f58ae7fd84f7bc1d800442cb9942fb9f8de0403045114e1eebedf9637051a30967277ccc5494658b53fd4b71bdc56da,
  0x1a200738de92bcbdf85a0b954a9766f574e7f0002a493d8cb97d9ee4080aa04a27ecede84c840004829ff6f77bc7c6488211c339b2de9bde7dfa2490041503689dbe01e82168cb44f75ac1a30040c2868895d5bf81a249037966ec5337df8cd201390eaf8f9abedf0900c6298f37cdb6dffe4a206119829ba3ae7bb7e05044886b5b7ae69fabf14de0215342c1c69b76c711a4c22c45521eea7b5bf8c4,
  0x47b51668db58f644521830e0669aebaf7bff44df98091e387dcffbf1fee26a020251695eec7337e60c000426716632ef3bdc24f90922a69fae3cd792b1b3604ece92d7bb50c4202821b1ba9f2fa8088635a92d6b53e3ec0eb883050d3797f5be81a000485b2dd8e4bbdf2225806e32c4db4f500888231365937fbae40ef0198360d0f6de8080000571f93dcf77bff04003a059637abef0f610,
  0x42541257ae45ff5f808b2dc64940fbfbfdfc260873a932a4f3866fb90cc208116b65cbbd7e40b841ba3e264df2f802d405479b79ce6dcf784d8210da49969c8db95fc08c9295f124eeff7d9e9ab76208999706b4e3cebea06220100ada71ccefbf7ef817c0448918cb5baf4b7b31b012022852f5bbba294082116d95d3fbce57e2162144c914d2dc8fae00410545d138bb2f8fbe21c17c87f12c97fedefd074,
  0x204b00c6959d7be7c430022274605cafbee85357228b21d7abb9c1920ca4d066edfcf5e8131402a0eb81ec77efbc05105d12fc930edc7defe0810241594365d9e7ee3484a0234aee2b6a3f6f80129028f2e5439db7df0b062a58622b7266fb7c0a2010215af11af97ef9518002010a342f6fbc2a380404b12793f8d77f032c0f826d341eda743bf250040461b5ca0f3ee7e4183403084d3ab7d6bf02e,
  0x4c802363aab767dce8a0008640689b7b78fdf0798040084ab2a8ca7c8300004a914e3dbd780214905872af28def1be05c0010128c7be6f35e09f990148aa93af17ffbf053010c1946bb5ddc2f0b38380c8b59cebebdf702e61e8616cace739ff7dbf0600140a966571ded7fbbe0e48d1931356698fbc9ef8a40064a2f28d75affdfcf57c808443772e67ebb7be629b0026f459b35c7bbefc093109bab5fd5bbd8aeab6af,
  0xbd508eb7c475fdef1580c861291aed4ebafe2086b0b054c76fc37bec00446c4ee4aa94df7fbe300000106558f6efbdd966004626ac25e79e7c13e0195a2e018da7b7de10c26342c536deeeedf832403519b6b06f6acef912460b416f353b5fc3efe363000a03931f33dd6f7e068803e8cc73331ceffb859800900c8655a27bc061908012597338fbf931c0014a1d2d6db3de3c31b010a3d0c1a9edcdd7640,
  0x1848622b4baece9f6c710d481b15c7577b709424c642877a76d81a961421d35b4ed7b97cb1498201158c3973fbb0ac5a4cd44f29db77deede7f08429fd51ba5835bde7fec217c1a2e5af3a29d61018d4b50ae6e6bf59148a32dca97a4feeebfdf90f002b030c8d72edee703843d6108dde5d76ddf11148432581adf7df73fc08355c69696f77df2fe1420c09c22d7636a7fdfa10ac83690949dd7b12c,
  0x2892060eb56eefa192b503d687cecdb77df7e4e59081438d9b6e3ebbf0855093b184ad9edeb299aebc2a2952b6b3f7c2e842620b72ada3979bdc08a109195d2e9f77be2fa20454220a7a7df178d70a0030166d3ad9e881221c7353f1ef9e5a108811b25f62ba40d84010d8b52339ed77c000e1f62472ded8b8026262c4e95b635bf40044083296adbd787e2ea053119c6db29dac15ec,
  0x89082fe665e5df5fa23609ab0c44dc77bf7bd7c19002004a05e7ccfbc1bb1097ce46da1d6deda0644043350b96ef73dfbce106b00bdb49b187af7f156f02c4625926f918ef7f08815d534cbbd607d577e7fad400561c1ce399df7841e4158d84b667961f30a08838998edb6fb7d376e0100832774d9ed3ef792118770518a6f7ddfdc490400f7a5656dddddff7f090a104383b55ce2eef326d401612492ec3e34c,
  0xe505c8a99cdbffb784c90202d14b0f27658898405111e633bb618554028cc9f5e7b7c699a00a4369d7ccf7f868201512ddb9ced773b7f900424a09192bbd5d7e08c4a053e20b2f7cbf640c11600e6fb2773b880854615a86e5cb5dfbc400602552437afbbf3d9a6ef408201076f3d75d001090551c076c7b3b8a41a6191a4b71ddb7d048e100ec35967d6efc0ba0028149333cebbddf422,
  0x481002c2d7d7b7fe7c0040a24d8e2d9ded866e138c249b6e6eff3e8468485041599b9237dfe00406926cbb526af1df862181a6cccdad8ef601c84408ddd2babecfb03b85e4ee5477772d3ef84804100df3415ef7f18c003c906f7b70efa5fa49020b6055cb9dc69ec15828ec6255399b768c158d068aca8d536faff756bd5f00886d88752edecf0e029119f36ed5bdbf7e70592098451996e76addf00,
  0xa324b7b51717e138002024dc4f5c60c6049858cf02d8bdf9ef846310c9153b641df7e000a0268bb6ce4f5867884a5c752cedf779ebc42e021045672eeb3ed1dc39316d545b13b760400ca85df2b387fbea2117f304abb08f633e09040248c60a7fcefbbf0100d410d8db3b73be0800ac26eb69a1a2a0c0782106c92ebdef629909b1b0b265ed13ef85880441eb95b89fbefb0afc,
  0x140c1b595bb762e7d852818365a694e377b90201205d65da2b3af21620d3fc1ac44dbfcbfbf0c6004034944d7721ebe0c0045062b225baddcf4180441183ba6d72fb1c28c315856cb26b9cdf82340a4aad1a997b9b3f2470183256da5eb9b7bef2504a0b9fcac3b2fbcefa1800100c198ad91ebbe0c91982a46f7763dde446406a216195d79cfa88862054c5896ed7bbf258e40416c8abadbb7579d2ad57,
  0x32809add8e436f77f88d009b34cb8bebcd7dbee1485142236c32d6bf08cc15901b0d8ef61f054c04ac05e5f5ecbffb1a60990e86d876dccef2afd90826c8b08ef1e0f605253b936652532f7e1a6d0858324c737ee3b7c42803c3d88fdcd9ddff09600c16f6cb0d7cf2bc10826689a4d2d36e7c430532549e93ad7bdea309c651209cb6df5ea729900c92f86e4df1fff0c7c2069449f2656c5ddbefe368,
  0x84306922df14bd7d980091272db2d336dbc42c67122d219c66b76077ba08009321366deede0882011ea62585bcf6f269005081626635f7130264ae9aaa9dc71dc3c6c81024d2d876ef315c009023b641cbb39e8a100850db4d55d963b51021042d285dc5b375cac5848351b959cbd5eaf70c004395d1d5cf1f77632108326ea8dddfbb2b860a092107524bdd8246004a2b538a566f8f00,
  0x220c8dc3f6c9f63f80d1c321f94837a7adf880088a7b32b1b9977ca300c00b0b23bb757cb3808510078cbbcebbdf7e308920c93d06976dd8d7df0b63053e32ab513d977f7c8b3209430892baef9efd537ce420a366d1d73dd98040006011b3765dc301c14c39d928db79fc2a80922228dceacbcfaf8010214020b2edceb158808c2a68993bb797be2740612e65a29af7fda2577e011287114a8b1ebafc374,
  0x3e842a21eb98def7b128004405a5b646dbefbf1097e90518b073ef76d800081001b1677176be000084b1486359efbd1020a6383074bd7b37cfe34003c4301d6ff772f7df838a78d894b25b3ce7f1828040ae94d3b69b460913014bd9d2e87e0441b063d5754e9aee30f94401a84acad9b22160022e262176aef40112054515c4b6e2f02ed0500a84361d5caf7f00488222cb537636fa02,
  0x221a6d265656a9d2604c1574d61b891ebf04d804561a6696e1dddf7008056d080aec77bdf47210041a8c4b5ae730a880014f5761aa93e7107788877ecbf363bb16d7fffe0b121ad8d2b68cf058040ad6323b5a2abc2f6d292e4994cf53e7f42802805a4631b9d5e7f173820a5a48eeb65c79c3cc0180862a6f1cd9f7880c0492826b693f737a30d01080a45596ddb7c3410d1008d32ee2800,
  0x3081b291759730535a0032831edf6916c21302435d9d9d6846f0094726ece7e83424e949d963db78bf8f6045192949961d8f7df851df22a6cfcfda63ef980122c6ac39d1b2fdde08428305256b9b7b599040a0a5b13696f34d826d3ff6fffcb8ef7bfff7be3f7fff5fec0d328a70fa15f8820c0a2ffe2a55eb2e12d8102a554e46cd6fb18500c6a0605d59d7be8c2f001bb21cf1b9e270,
  0x41a92031db69d5de1e002a66c9736ef6cb9bf8330448ccd4a4fe6f3df68000450d1a5bb2db879e0982890da54e96a7ac7fc002a91852f99b66e9469001c0096b3737ee038094a421262eedbdef7f832011b653b5a537de22a80290e25cb79b27a7805402c1eb68bb7d339e81f60100510b98aed5ac47200447733fd563730401a2c88f6bbd1fff7b036004352b69b18bbcf02c041453e94c6d6f3e7e154,
  0x842a6664a6ee873ecae1d029a346d66e707b3660424a72b316f6f133fcf924e6a16f76f6ffb11ff00743a1c36aebcf33f0940040a3219bd5e7a06e02054b192cccbccbdec1420a0cc29ad23bdef1058020c4064d9ecfbdefe2388402c65345561f8020341530aa70df2e90d404fb0e50efb3dbeefc46c05a0b0cfedbe9f67c54042004c4d63eefbeb0b042132151671ed5fbe0698a4c8a19f1daf9ef898,
  0x464e81cb8ebb76f8f849a09c03d330763bd77f1942419a6166df7b8ae44020a14af9626dbe7fe85e203151b2cc9dbb78fc1508142d1af576decba00020ac4bf69977b620cc4083161a2b1d901af9c02c01a5d3cff686811ec8a24af7d2e267952dfbacabfdb3befffffb73af7f7f801364255e596e8b1b280a40b2387bf7bc0000947cadb35778f7f77e24449120e90b34f2fbf09998051324b8e8f3df3928,
  0x185023487c7db7c6c382d2503976bdcebbf8648301260671df77df778028081121ebdbe798644d081db5bc6bbfdebe54ffce9c8e093c1f3dfbe7b915c22c5ceb6fffadde0af7ffea182092d07f7baf88c04012ef41b5b99bbe14021186a996ed73cf3f805b9305aa2b7fb37df7e19269502cedb868e3ed1ec30291247667ab78c2d8424d205dc9a67efe163a45034558b81746e0112681ad629df7dc38e,
  0xb6802b09ae75d3ef3e10149032a1e467ce6fc19c10c80d9173f39ebd290b23c1d966dba97fdfdd140100da563a1adafdc02010f662e5d35f027000696f2321b77fdee20b604406474377f35b6fa08882282a93369dff752b4108204aeb6aed6f9864c811862d06edbdce191e401e5b259ffbd3130f24910ef573beb6a00c10b2276ad8ef9f78ab7cb082ccd56ef37259f06144a23b2c52be3cc30,
  0x313b163cdb1c3f6f07ce140d66b2f35f75fbd1d700025ac2cb7ef771f42c0100822aa9dc6977c42d014c4596dc5b97d91128010d635e775efff4880102214246ef67d7711d704fc183b26db6faf7c1a02a05fb35d34edd9016a10a23496cd93ddb6800004883db49dece6fc699e2428d0ca55e1f20e709450ac3b97bbb7f1f806120090caca97c5a10445ae1572bae85efe0064212aa2eeaf9ed91ecc,
  0xc1962ed5b39ddc61663004eb5736cf7e1f216011821f6caeebf001988855a9ec39ee18010106e83dab63e4d60881544e1256f77bef1c6048e06a48eae337c15c0aa9ee6b7364f7bf1f0a08a8560e9daf5d6f617105c08a0d95de7debdf48420219669436ee78fde2b8001656dd55fcbbbed2c72281464d1b7793a7831002c2118c6f5d9f8b0b105077cae3af3ef7b899c1f84dcd03b6f78e9858,
  0x1044208afdcd478c0c50931586c97c00c04252aa76de3c4ea1382d3aedc7776b6cfc030a812703b3cb7f107cc454005bbbddefbf02c0f096a93a78bbeee48000135aaf668b39eff80018a6661bbef58deffc0b83962a265f57f3c8480820a2b583a5db97742b00560b7686dd73f3f40b11ac02a6d6ef53f70968a46cf1f294ceee703600e053138ed75c703400a083629d9b9b2befc0c,
  0x15500a37565d4a080aa0360910fbade5510001042c2ecf77cc4e0001081aafafb9e06c701470aed0e5befbf7c2181854a3a47bdfcc2c3d918fa6e92f9df7f881c46286d4437affdfff0003412ed4ae54dbcf3f00814242a363e9f7f0c28801d679ee9b4fe3042a8520d355c1fb8c6403277d4e2b7674e0d2c6e293e3b9bdebf82dff848a6862af6ec2c5e10208cd441c77797a0e6,
  0x841a12319c73af800028915a80a67dbba30041a0cd5cc9e99e3dfe0002354c8f8e67b688c81123108cb877b1f90400995922c5eebb7b88630020a06a6513bbdf57c8414e91452ddb7f5d6dd6babe0831c2b6c37adff79ff00404601ee5ed31d6f7df21e04205920db3f38fd0c00b447976a51d909c0257c4b66a7960de0b4000890c568af75f42614408b6396b0b7a8006f00854acee797b802,
  0x112a1414db8dee3a7efe010632e931adb3cf612c0528b684d93b6bcefc414025a26c61d3b773fb800722b693eee469184019aab06a06e6f77f23c0472182359376637e01d208019eeefef3ffc15840005134acf7aba194110ae1564d76344002d54456cdbb2f6304c08848a147337b94f7c8e32651bd4376d63dbc1017143db56acf2efdc6dc28e26948e6dbbdce0119dbb5d5bebfb6e7df77f04,
  0x18556afad6efbcbf73e2403100b14e1b76dcefbf644040a1636b467d9fb84c052350d19cefbf7d033008190423b19ef1ed90408041751366dccdf88120652a60e7344bd8601d0828f91d9bccdf9430090c19185bdb3e1bf210a43455116af76edfe15106854aa9fb9b57b1fbeb4720c8a88e6e3b9ddcff6117027552616a3b3d8fd8c7002104a8bfdffebef4060012a8f750f6edbbf60c4000695968756c5d71a4,
  0x84483850cf53cc9949088ad154be73d74f021ab69951a76b9230245482d7cefde7ddd830c08d8227a8ceeaf90008085116e6da4c6dd858958212d6b697b41faf1808a482815df99cf610e018c9f610f58d9ec23920024344abbd5d7c4a004121fc7edfbbed903e034c58566b9fefec37c8002dea97ab59ae755e6060244c37c6b2a2eef9700000c25a8cb6c3b1e430b420315566f05460,
  0x42a826c6633767d84c00531494b62ec76f71a1c50a20a9bb7e5b4e9533841cc0bb0567379bd17a055e9b130d1dd7737141894095cc4ceee7013ec8a27694b48fdfdfb1fe2442c2d0699bd2bc51bea0b52ad60bb4cef42f81185105d57beed2fbe10814e0534abf2e74fd0a2c8832d018d53efe31c810e05a86b6e6d7d7c83d400a514392d1bbe4d08205225a9ab3d5c860c050a1336576ef37928,
  0x40586d1539bac5a902008141151ddedd318e3040c949a3b74dec63904351512cb3eeebefbe2c5a0283350d32d9f7d9901040e837a8cbaf77c0ce011015285cedef62a0aaca133a6d6f2210482242e91ebb5af58868a801564ce5cde4689840c0e1605c77b1c974c8aadc9c371feeece8fc10c812508d73db8636c4121231ad7b6f6a21f03c01146e6d7367b031044a31d330f1cae7ba22,
  0x422889962f2dd6fbdfbf8419080c886c5d79eb8b26c04ca129aabdde0701425558197eb175fa1db4465895385b7ab6fe4c6b411b7dc6d3abcefbc512040622b6bd76dc7f26200caa0b63b4fc77f0045104360f36ed997c022112130f75cee2fc700089453598b57850868072cd95c5dd776f7c7de86c80ab14671e47ba75480d9219379fdbe944d80221172d9daef6e01dc4284248d5d3bcbee156,
  0x91a6485562f63df20654815085cf1de9e2c9484d83161e79af844d8aa131dae89385582004ddbe3194efbf11e4003515351bddd95024e0136a54e7fef7d301d811c6d4d2e15dcc78b18908481b36cdeee5e12d2807a69a4dbbb390be6306494a8f6aeecf927fb8272a07586d7b38dbcc3ec06da2523bdc50ffc2201c49d39de3e07318340c4835cef78ee49849865b48ed97be5fc28,
  0x887931e0db33bbebe304043032dcdb5dedefa3110209930db996fb6ebc41443a662dc0ef373c3c00985d1453b7e5e2e061405cf3b7b6cfe7661a5a20a123aee27720cd0040b11666bdaf8b00b0345937566f2dc46412045b538d39dd390003084a62252afb7f2c0a087b186b97bafe7847760c10844dba54deb8a8821498a6b57abec0be1492a07acc44edc148d204d2c94ad365c68fe,
  0x10c402967a37aadefdca408304541761737bb4f070b2086d283b5ab7dbf101157755511bb26705008341dd670cdeb7ea0f8082c40a636c9eecf1a6214f26adae7deee80b9fe39442a5cfd59df3dfbf13addd316c69966afabe21c513095b8a1bd73eef96a30480c0ceb337ce7e3100822b962ec6f37dbdc18684116c46d677dd3f8c1032a4aab914bcfa75c4105461085cbbe3e282c2bf457647af5a114,
  0x200012406b6ef5f9f84c20048722ce953be589100482a229ad59afac4a004c08171b0f7b40004404d2e3f96fce41ac005113ef555eef47823081426a79d577397140022430990cbd3dbedf8660280451541d5d37de49000888c5931147cf3f2180388286e886db08b480826002a956ff980750e225a577773bcf7466082005092ea3bcf6c8c0141bb0b8bbbb2b31000003505d527cbdcbc08,
  0xf00ac2d67699cff854202ab04566dcaeb77d86e809eda262cdd1c7b8944840a22e365b397ed290060524844996ddbf7a1b0c4090b0464aae757970002b334ec039deeee0b10002a2c12bd6e27b090002241a21df3bb3be300803478aa8b1a7a7c160015905283c776fb289e0000940c4957375c7c48015015c565be0e44b8042b94bc7743dffdf3e240c4a64456e45c9ebc18002aa20685bb3bd7b818,
  0x2855a99d3399e600d0441a490dbd6f76fb40d22521320b7ddcf79e7e162905fee0d8fa47fbf9000088a954e9ff67d48e985568406ee87bf03c706129f56933eebf7f9f06c054c4317a3bc6fc63100451e11bb631f7c008493c89927bcedffbb8a4790a34de41bdd7af8518142064a56e3d04101e4c6fcddcb75390b0312616464ed72efb0389481191a1376ebb142901334de906aeebe10,
  0xe16086c7737b3f5c328020102d9656efaecfc102531846a9a6c7d2b90f0003403159796bdc84cc810a6a6960ebb9f50a808145e0da37767be11a0053cdbfc2bdb97f0a10308f9c5d35eaea4272a10b64ec72dcf5f0469049c752d204efe0381c31a621da6adb3efa0020700333371773be4c75428713523dde7d04d90a489518ea7db7d853e04026a0fcccd99c2072581a770d7b3f08c,
  0xc0161b42e16dedb148045c90b2db4a95e1424887e75fac5b6cf9e20988103330f77b9c86bd0e23c89075afb1859fc1050009aedcef09b831264adabf77e77c82476a858747ab4edf60a621109a94e3db7d08f0c54482b06bddd98ad8861b1ba1d13717458e22a2c23cccf6df07c427704001eb49fe8c8787853f5339a5d2ad5a168496d836dbde07860802572ad6165dc0f8,
  0x20460ca1df37bb670bb78c34e0ae2ed2bc6fbd12d008200ccd8ddbbf1c70f080c25f76c769555f92046cad4e3db6dee410220819ab4ed6f7be0d1b045035e4b9f1e846fa5de26eb146bafb8fc888204da9432cbbdefa051022d01666b6fa046101c4224fd7df7e28224066ec5add34fdf48882070d0dd6a7cf8e1329064cec36ddb3ef710ccc452199adaabeefc01890059071ae9f3df38a8,
  0x1c90a99aabb83bf7a010a01db61acaf45f1b032d02c2dcd0dbeeef5220012819b0aec787be14024456ab2157ddef920e006844b3283aeb0fc320190836cba9331ec2e89809ea9177aa3df33f941380bce83ef763efbe2000450c3b1c777af7ef080024065a2d8dbb8b8000076885b969ee4a5000a2a52654b42fe84c01044535715cf8f824323a8629aa74756f0900a9e8b8ccd31862,
  0x802859d07237bc40cab654eaee429f23703e9db909e466f6f77847fa408c16beb599375f7c6a32e312eaa4d4e3e8d25010436e6b2fdf6e6c6043183053463adfea7e52c0927f53e2bd59f7efc461402d8b31cd7b5de214cd2450a3736b2bd360df8120532d193726b9f31100051945b2aaf5bdd8c28804652bb2c577b78c378e839867656bdf33f0e34c2068cb56b7becf233101481c347d776b500,
  0x2042d171ebdbf230a80807971dd1e7be8a00410d31b45cf9f7dca4011254796d6de6f7e0428130b8590f6f9e1417907281a7b70fbf7f18984a511b46738cbf2c1900efd2514eb7bec60308a65421db5cf37c308c190b96b4b69fbf05882051a5927533f380180222293eb4b42411c9ed56894d6f57df7870cc65094ea95bda7de1c101024e20cbdb7cb111014a258199cf70a4,
  0x993ecaba5174e21295602e8b550f76bf7e2b0040884e89969cd7e2a0500c3d16b12edec5a0811830a5b1c9f57423010e202463b7765bf8e40011f295b2cbae5fbe2c4018cdb06e36e37dee0970815c82327aefbed22540103595c01bb5cbde18800928c5b8cc2f5f8a5c01824059a4f63b5453623c1098ec49ef3eef89580080c1dd347393d7be2481aaa9040587afa54a210811cee91725bafc12,
  0x91c0b2bde4ebb5bf040e012134cebde777e0180049c13866cdcfbf7c180025063cc7569d02dfd00d912b4d3f76dc219a6404d89b77eb9fbe801218363e67199dcf29002443247c339efa3f0600605084eec7b5f77c14070c88575067edf3c210b4ca98768bafa132e04120e9b89ce798b020556a5c2ceee7c4101885127b43eaecbbc18c1085cbc6de3acfc0a6cec053d368f7a7ec84,
  0x3aa20e44ae79ce43cb945da2ef77bd1f555e7a929fcbbd9ef7b5b7e3f7be5fd00089372e3b89ddf3f12c2000bafece67febe790ce43ea82e4a2bd7ff83354850a933e73917bc760102a8541b8b3799bf0044372e36273d3af5e2cc88414512d69bd9df80296429563a4fbbcf1a8897821a4b3b4eef4fe2ac02451527bffdc1f77d8910041d1a8e39e83575f43ccca199c7dbf3e00860428b5becf78afe570,
  0x812e16269c739df3f1804a9d1650db9cdb6df0cb094d833291cecce6336ea10118ab3b32777e1543a904b18b0e5dae2560018c895eb677a5efd92e2520a561472f3df7d78c060f189853a45af8d9e029026747629a7ec106002d19db734b3b17008017375302f4eef06000a0ae4c8ad588d6f008113b9754b176ef8548ab037ba76babf7f6fa0604352855d2fe67f158100700ac9db1eef9e08,
  0x28398f66ae72ffbf737e0d0b0cd5a8b0ef6740142088b96dbe34fb7e150100906859d6b4dd8a706f41f1543dfd2dfc415d11e8fc354d9babb2cd92caad472dddd5c96249dd42b23db2f20194102c4ebbefb1efd31308ccb85d9d5b2b5fcfe16ce69028643aedfabf8c7c0951416c980ed7d44128e4b0b1ecb0df67df194c4054231a78b5c2064a80d4a97476f673f8c4a822602b266b6af47d0,
  0x43166b58d1377bdefc486146a180cd63df6fa123db0a1f50d67aec24420860b4aa7b5fa0d02272cc8524e6bdfb7060e480539367abebe26c3666ecfcf06befbdf7797fd2152404cd8f71def811980acd58275b2f843550496cb492d7e5e1c133375e88c0ddf7d021102295d89dcf7eefc00622a52b8ac3b3cef0a60d0fd169236d6decfa01107e258461ef9ef120a289271273b0ef7504,
  0x3006d76592ef6c9f156afc48ca15db7a1def7da7f7885e22d1a33ac7df3f0407c102e19b3eef819304a890c5b4c5bc1c130480f4dadc6bbda204114f11b6fd777fbbf7800a22849d23dbe5afe0c45055a6a5a2fb9bd7433080067db25da6fa7a33981010e274e7f7aed682e2149d90c4eb7f17bf84304d1aed577bfaaedef55f56f8004358d8a58dbc8015729b2ab976f38b020411b29b963bce9ba7a04,
  0x16088ad52779e618010271640c6e7baf840004648dc2b65d767c2c87114326cb3ac5e9e34dc0071c10dad73bbdf02e02a70adbb5a46cfbe2b00041405499e6f796300022492a2d8bd87b6e2d002425dab2a9c7ca3110082c5a315974ec2a1024a80e0d6e7771c53100bb35a9665ef5f879603501558bda76e2f8ae0281071995b9cb045d22890cabb6dd47fff8044448c039a9ef7b3ec88,
  0x1a080986ceb616cf9f86002f64409459efa7be198037f651cbb3b2b993c00024594a160e7797e2b1001529e8cac5daf243802849970c72d5b8e242ec5a55efb3773dcfbf1a802a54c26c762db7991910012240d9715b1f22c0080e8ec5d1add5dcf7d0c001a1b3111e9b377bee8002858cadcbbb3b7b61000010d64e9ab64f738c000050f092dd96c7c4c808a25b0b13338d53df4a08180440755a555efa20,
  0x2aba166f9dcbceea1dc1809144ccab677777d108001035265ae47ef78260448d67516b9b5ddebe00001014b7703b66fdcf90802830b2725d6bc0a000045451a12db8ef03ac00121598acdd0b1df82200e02515bf6775e993a4008a86a0ddad3eef3e4c1868b1848aeb5d66f0c60801eafce393bb5edfcae004050b19d68e666f3bf8a001000886497717408150483b7697d5ea9dd0d000a29031d9b6afd118,
  0x11a85013592f2f7be1ce0601848a1b6f7cf061982a24251c7dcef5f310b208c9a69a9d1dcde7f28080b55cac377addeceefdfc080094db8bb56df3e7d8c80440b8516af177df7bf88c01633037bccecf8fbf80202d2828b71b74fb9fe04009d28dea56a47bdde3c030143413cdb773ef7d8610160a2b05bceb776f707f8003088e2465fbbdec2d0004051cd65999b7fbe0cc014a3eeaf9dbdf7cf83010a521317c76de5e064,
  0x4100513763f695f3df2af8040092c5c37b2c76e081b140e16e1adbb6a908806433528ddfb730680104a0bb8eeeeaef18f30009116649c55dfeefe360140041396eceacbef7f80c97058a2b2758defef82601035a3333ae0be09f802810c34ed4c5bf7d00043144caa336fbb7d0c012061b1ceb21b7c16282061c985b6fabb0700291444d5315bf18100824da18543d3bf4fe018028106e8db93979c30,
  0x600a83594ae45bb7f0aa4020b115d1d31f7afc7000702c4cb98776dd9fa0000a361449ad9bcbf3f860008521c45c3ee6df7e2c600058669b3bb56f8c321d9b9a9abdbf9b17866ff804ad24135ca77577b72b89b00446b99cecfff98e43005c0e893f3cf80c640008a3153deb9e4c0318277e598de63b3e28c02828dc663373efbdf881422122c1b9dc9defbf0901f90ca82d9a7bbc41c2d05356a84b77be3de286,
  0x1022f788b3bdd9f02981d0362ab6b79b3d08b18162b5d235eeffcfb4230c0206ca43668d73e8640822194bb672f7332025026285d64ccad660c2107d24cdd96edaf18304028239e5bbbe7b8e1940c074250a73d7d3ef430080a13a8b66f7d5f7e16ec4a5a5b1198db5e771a0040526f31bdef7777de7cc602b5d4b095695eef79fc318c24508916d7d7cfbf0c3600452dad26f2bdef1f86580639c5a4dfb9afdd9830,
  0x1045109e3639cfb7f2c000032a8317625d06318406b0e6bdeaafafcae04888609b9aceaf6dfc8014802b256f5b5f52ba5fc9a00adeccb3b64f7ed00809129374ef3bcd238804450c42716e77deee200018257051b7d3dcf6108049458f5567cf742c0159d0d82eec7bdd5f860c0e77451b8cc3bcd16000480415ea336fbf7f16400a642c5ee6e73dd9e8663803433da37bcbafc6000d141feaad377d5a0d6,
  0x885576d4d73bbcbe04b4c6055a5d3953b5ef87188881880bdefbe1b7c0701024c298d73b77dc7bbc3e30144516f07e737bbeb034014281b96b0edeeb8c301000926c2669dc7e7f80020b10305add9f9f0a30c0c337d4734e6deaf1a419247c4c5e7fef77cf86000214540a7357cdfdd0c007487c1daabcf77ddf8600120029653b7bafdb0e7000c03e172f3cfbec18c203092a82adb64e9930008a9dc55376ddebe08a,
  0x101188371af5b8dfc24c60136cd334aef778ae0246098f6badb15ffcba00110361af1eeb4efbee570414646d56af2ed9f75f1b0a00331a81dcbbd8fe1200216468cadc6f73e4250d2204d1b99ede704c01ac6400c679efbdf71201105552273de5cbe25000412955324eeddc0d0809058840ceebddc0c00819632851dbccf86000158536e7af744000503e53b2eee0cf8c4269047fbcbdb7aec5fc0c,
  0x214849996deb7bdf8c994802105b5768e1de5e2e210400cd8ab6a67dd5b00400948976b39d9ee97f7f29000a25209e6e6eeebf764c00425aba07b34bbec9e000211a884c75eef88a1f1127a4cdc7befcd91ba11110da4758b76f1c6a0460d130d83b5264a8c12d15fb8eed76b8032c13468bd93b975d3f8500110105b4af69d2f95c02038b8b07cbeff8fbc2412052459519a767baf2b80012819131176cfec5d0,
  0x20802454c4f982005013dba65bef3df7e260109154cb32701fbf8d4c0042b0a8345d6f09f2328812524976d1ee5eece264100aa0291b1cf6f3e1980000105d4da3f6cb93380ac611063b5877dfc5b0060154b8977eef96dbe570106561aaad57c56190002960e36ae3ae5f218ee019328ab671b96e5b80252437651a87bbf9f06804804f30ed6fbc6fc603c7d415836aebebc64001365b373b76df7de0a4,
  0x583461d1f2cf33dff031801c4db8cb7b6dccc4635a015b442bdc29924022c5ac55f17efc44b22a8abee6dba6dde2fa057f7f70883b3f5b3f7b1fff001881b0a3bbeb65d1c4c20088a06e365eeb7ebc8c26a2102e8b9caef7164015124dec719fcfa320684a1606eaf79db97ab6b0175ac688d3da7de2009702dc9e6d279db38c0048b0520d75dfbf06000922b8b15ab3ef87c61900901da98bdcf79c60,
  0x219b282deb18f79ec26c2051616cd246db7af2b80b68848e4bfeb3e625bc002122dcbb59ad35a2400048c635914634d16200542a358b5db18f32b180280822d6c2bee68600047590a2ee755a53001a34e512eaf7d170c05a8c3356d75defcbe1e40004d062b69b4e4b1b400823796ae6f3efabe2e412404ed28bde7aefc62243c481833d3df7cad5ff8a286824ff4f4f7de5b8049042cad5b5d77be0b64,
  0x1c4952f7d6b797d084116115a6ce7dc5f0f85093214ced3733178002b454654e2f36efdafe5423a9380367adea70a45096a5ab6ab6eeb1d7e0111f29f711af6dfbf84a0012050a7572e77dec64204830cc736eb77b119809571303acf6f7ae3e350014b5b9964deeb9ee7a3a0808adfacd4edb93dc64e0828901573de1bbc9c8099808c6bb6ee3efe200050c2d0bae8eedf608704c51b22db47adbbf73b00,
  0x206524be9ef5bef64c09a54a328ddd669dc780210b251b86cfd27f156004824970d57efba19c0807c235790c30300042513524e4deaf0de00185105a59ee6df78124067dcbfef2b737bfd3bff8204086cf16ad70b2642081b1a9ce99efbd77e55abf000a529f673b73be4dc580008d0290d9ce84c4071220925d77d3a03200c586565b8adedf50c08b7303f548fdbdde7428041a298771b47b8c44,
  0x76c6cce95ee9ee0500069dcc98d6ce3df74378c93a035e5665cf9fc39800c5123950f3bdfb11e4902c530bdd55e3c2e00902024f7715dbf7e1c1011644db3946f7bce180022881996c57d7a14180084220c4b5dd883ae048a2a49e93b559f0e600189794a6517f16ec6405147395cbe5e9f2c481a018a88bdd2ffdf8670000aaaa59cb63bdf2040c8050d26b73cf76fe300000562afb5b05e789cc,
  0x90589f96d5deddbc7d180049203a31dc73beee20000e18483f1da775be546004445c8669774a0d2002a284c9dc5ecf771e180884da4133dd9ef7e1409082a60d22ddafd7c4c00095590c6ad89d78010060626ab0fb73fbf11c00904158caec7778cba000512b33722e39e7e0c08458a0e1c5a785ef4084916389dad9aeedf0530014004bac764f679b0c8033206d2e2ef7b76198065465db6dc4d9be3854,
  0x2004291b974eecfb2f000003054920f69ebe81810456132d2f7f7ce68c02825b8463633e3e78d00042c88856b7427d2302810d7224d79c78c300020b2c138deeee9c207028a2458dd1d7bd77e5aabfa00102a8eac5ddef1f03009e404d29bcef7afc5fc838b13acc9a57cf7fc6820f431acdd0a3a7c501000d346b6b6f717f9f3f1804245261763b767defd24016c83b4abcd8f3de0d440714c54d4770fba2f0,
  0x2a128d64906e79b300005a6ac4d5434efdf64e0208f00ba69b7747e3000020a48673adb6ecf83c0102d598cb35ddf2c2c0c08b43d56b8d5ddd5ab03920cc6ee6f7e7a63c3fe35055430772af73e4e05b1698aad1b84217a0000890295d39efdd7bc18004105626bb757c46021292b06c5b3c77370b8022102d881932fbc0e00432912369a37d870005880158ee371f7c001ee05595ccb9dcdede20,
  0x14fd091bc95739bdfa000120d12c8cb6c3de3c981007ac1acb68bf6c5b8020f29970b2def7f0c04c2bcc9da1dedbe58a0005430149ab23ef8eb23184516dae8665c9c173002852db04773ef700c3c0a9289db57540d801131069a57bcef9f5b86e02021651df6b6c4a53c10e72b32e315df5b85608801ba7f76b62fb400a4bb1116b6e335843805193b531b6d9e7616008e25085b8855fc60,
  0x4e04aa136d69ee496120010bbbda7bd1af9fc6058c025963c7cef7ef10c001922b2739cb7d3c580c34438a9addddcbb80dc28042d35662f67badf8980020b2b152edbddde7e2401448b1496cc76e7de1800a3a0419587c7d3160020096034726ddd9f6f20100048b0b4aea7df780600421654d32b95deb84c10048d220c693bd77f20040211489d6f0d7d9f17200022a1888e3edeeb2b002023b62bfdf395898,
  0x54440b6f5edef710043065575acece6eedf878022749acd4bd9b9ddd7800001016e42ec9b7df7be200209454ac3355d796fc470004884ed2da71d71900109711b2ba9d62ef8c080922256a36dedf71060102847dada9cde56990040064b990ef77ddc9140227666c3be4d4b030648afc4aecd715a0260c09f14b4cc977731888131dbcf7b7676323022019461ec26db7bb440a96299b2ebd6dd1f731fd1e,
  0x889446c8db39befc46c01e5006ac97db7be8c4004ce6544d6bbeb30c30782b287b2bbbd377ded55b680ce00ee8fb76b4c0c003206a533a7dc7d944201229717bd656fa8c20885c805dbbbdeef62800005490176d87bb3dc27044107e6cd7973b7bb71e002017c05ccee7bdef6f08c08104a6286bd377bef8700000a024cb471cb8a0020845c745d79dbd14e04009281679d6f3a75e181ca28961dc7eef9f5fc30,
  0x351c0568e5d7beed08c004a246b5ac653c11c0c00a87398addbc8194103318336667b6edfc5200208c95335d8561c6101864ce9aa97df0fc640080045d52e6ef739f0c026ca62850f6deb6df8c6210104463adaf977478e40209144e36ede1c97e00252224cb586e73ddd098044c343dee36db79ec193c55413aedae7d97dfc802ca43530dc9b7e7215000118295757a3de3c5808860910a1727bdc82c,
  0x7006d490ed4b77be8e802810d887ad1b2f4df8c4011062b98db39ff6f3c6618242c0b9858f4f7dfc400c02a1a66acbbe776f0b04114964b33ae2fc4c018985b286ee78ed135020a0c18dcc72cbf513300b242122714b76fa050802286b34d7b66e6c9202000357d82de9f7e5800282194d6638efc52012621dd2f464e99f000098857f65bd6efbbe7daab5f2c88379b1b75e577f234c181736af0ee61a90c,
  0x334cb6cbbb6d7804c121041763ec837bcb66038fe807e2637cffe14804151a5039757577ec54c2092d82d9a77257d3f030428c11cd6d0d753df880240392d7799eeedbf7f3008120ac2eb0fb779d60301096ac398b7757df7bca980173615d925b1d5ec44200652a76869edb9f8c0004009a70ddc9eb7f0000280141dc27df824c2020a104db51eb0714004bc17349d277cfdfc4015a95100ed3c7bf7348,
  0x2e46abf75d39f7d42fe4183b5b51257acef788e225c1a18da5efb3de39000443ac9743a9ebef2ea00001531353d7bde7c20002a70b613e75f3d03400490db0ec7633bef7163000106a9cd637b7ef83000221b0eb6e1fa7f0401385cd7349eeddbaf46421a78364e2a7d5e11820484034ead547cc43c01750366c2db7c1138004c01599db2f3efad230922c253ba0f571e4c0098905bb5e85df7f1c4,
  0x95010369f437d85c861061a469daec37c52010e198cbb7746bef8e05030834b95be777d5f87000c9154922e7de9f100012610713776679befdfc1121b68d057775eeed784c104a4188c2bdeefbe206065409acc85eeeafca60802e29c91fa2eef7b1004902c26657beebf0b80001d1312697d3d5f138002061211e7fbdf114942ce10dd6e2ef6fd7e30f1e0271cca0deeb7ce85b4]

set_option maxRecDepth 240000 in
def nomatch9Colors : List Nat := [
  0x13970b43943bb3b960f505316082bdc071000244086609dcf2b88805400c8a5ab01b6805503128755f2ebf2f3488cb4b34b648ee109020b9003bc8e007940e69666dfa93c10e130a15c5cd97a802058a9252f2e57df032c8215005b26afbc1001012060d66763e21235520c8a27edb57af9f690d0a413a9bd7b016c0140b9398e9032c9f8143ac5782a8517c,
  0x441292428fda3c89b002a092e42315e1b64001844ce48779edf0772e0401273ac38fbe0cba922148e71d27405912265ccf9f3a5fbb842a84c511c9761db203c2a50b9a997d7b7608c456df2449233c2afd261128065b5a1048a0216564c88af778040414212335adef7823844e642d24eeac1476ca48838726d2fb02325866c73be9dbb61b0b80054b453befe18fa,
  0xde692721aba694dd4204b1aa5cb4f0f7b8280e4f3a5acb6a57ac10c14b37572b2a6cffd1251a9416090bbbea3efc130141753ca19fe25d84c64cb56e25debef24c4116284d237667b5644ec108c02858fef2de476c38845237bdecdd8fce5080b14b0a7befb06dca7550dc1173e8224b411751eb63c815c4212129486977777831fa201932359b66ee834d542194d8379837c346,
  0x1b8a445c50d7db9d8f0d6ae4694bb6c2b1274fbf702559a0cb2b8038c021686aba8fa9f0dfd622208a01e75f91482088c059733befc42b1405511a65b6fe24730688227a93d777b02c890b640da2ce75db0e10102b2584f692b6fc8390b103680357bbf7f292922051c996cd5f0825044a8d8b731fc1b159eecdfb65add6cede4f6f7aff80e179502d7dfefb0c544b2399bcc536f6e7888,
  0x700492f0e73b7a846a214e76a2d96c7e0165859a09aa8d5eaf9663a623024d07cdffe271c01638415792d6d7f0b7600000518ba7afbe8c1760000a53cdd45bd3865c801286f924cb7f0089c54d7673b2feddc3990040386836be71d120a8b2890caa3b7d8c4418934aa26b3b5fc44a8960092e8fbbf14123071d656f5dbd5f7bf5ebed1d735012b36751fc20a006c41974c63c4e4,
  0x100654b2363db5caf83641b21b5bc96a05943f7c2e29aba2a077651b798850c691638ccebe6996f022232d152ee3bbc020e091b46b0adbdf0830126043227deedef62600e0196e436ac37e15b2c0c522127771f8d304a128848a6ecdfa0b4a344a9298e3be10313e290f8323bbfea8955b1531fde1aa81fca00801364def3d716400009e9c04ddafbf066f22a01a03d4776f0c5e,
  0x285911043cebf06cdb8065cb53de5ef5f7ad7c3fb22243e573b1ef72077220210ec97c95f066684425689e997b3e29a000289611a9eed42400610584ec3beff12460114815a52cec42115822c62badcd5c25c0422c1335455adf04d04482c4df3aceb7b8430428642a39cdc57c1662c5a8c27139b8261c04281c4e55ea60dabbc4843280fbe3064140d26126b7abfbf943a,
  0x4414165362a75691a711044462e76ef6bf7e01bda2281d82e7ddd275c82296489702ebbed783a322021b472c35bb0c80a406c081bde7bb082200e90dcaac00ee640629890babe0328106188ebae7aef927501b98cd40663ddf83ac642a504b65d737ce3d101a0552a91b6f14f11109f1492e4dae63122e78203b9da5dbf81bb89322000f375b75f09ca6028c33856fb9f7c706,
  0x5281410ed1db6e7c44e19818899cd4f76904da7402997236d5ef20660804422cdae7dfb1992a048e2d19505e303a55a6d994743dc41202c318cac70bed86720008c089dac3cd8364002a2f26136ede4508412223dc32d6df1239b663c2827b72bd627dc031800b12e6dfe3685610885d4a4d60404b02ca67154ebc029c3662016637bbf6a0ca3d4092196da1b7c26c,
  0x3b16e50c5cfbf10a016b37281773776ffffe2041264002ebedf7e80680069e1980777eafc226712186c47694f7e05e9442c68d4754ef501f1445148c88dce70680a7648a195f0df7d000a0c08a3ce65bdf1135ea73d3274cf70467eec19a90794bb3cdb3b328cd0a1944ef7dfc2b30a1d162452bebe3d1300042aed99d93b4770a6e1522145cf2ef3cf205e86043494fecb1446c,
  0xc628a462f6cf8438be2a203bcece7c1b31f12482ada5e6d03cdfa3f3e6d162adbbb50b055474eda5252e848ab0cb342dbe748cd1a7b051ae1d5e5ddeb8350012a06d92a54fbbf0d45800c80de8caf0c074c640959eede7defc40c846e1861bbaef460069e46e5e6dfd7cfdc81104050a25df7cfb838022106d6a69ee7f6fe042400b9c0f46de7e4c10b22e5488e2f7890,
  0x1058aaa2e5b69377ec14c27228b3c36ddbde7e1298101a59897137ea62646201c729a9ee5bbfc4058b218c6aacb6b8cfc45c00a699d53ba7f0a0ec180b7e8f39defc48a2bdb492d5c7dab4cfb4670ba68c8d93ff7a520595b890fb37ff81ff9ca8e0611a6bde7fd7f212a00b4c14799e3e036601944b4587fd0336100478c6c27b8427c672b4b0d76d9d151686a19bb51187d8a32,
  0x504c8435b35dc8de3c1a914a943824efd6136f20c0475a16ddc5be0403c76b65de1ffb6f516d3622d6e982bb13dfc03f293724ce6d4def5f620c8832438673dd79bc0300b8142256cfdd7e01927132d551c5ddddd7ab55dfcc5090aae694c770a78010ad30d322f83e043181a9a306df5db418da08164359d105bbf18c024228445cbff7b02808e482dc1a9bdc684610a8b46427ad8b148,
  0x54101d99fb7befa858f12c1250aeb4e37e06c060e176370d8ef7129400cc04463d7028e2840ee4a568e7da836700db5223036eee7e01a032d154c0dbdeef2200148770bb35e37d258167cd8d36877b3e0d0108240c22bbe1ef813cc088855611de39f8300088233593c0f86b89c459c514e96e7bf80810af62bcc19fcde89773400cf90e6e0edbe222152e3159173ddf02c,
  0x102322feca99dee434498427729d5359edfd30c0101cccbd0cfb3b026d408a30d2bbd1f806865142902678fb0469408223b79e5bfc824c8e18aeea69ff3c07ea40046a09b62cf822c18e18c70d9c503b70181324b3db75f3e48d0c001990e5e6f763203f102baddbbf30fc506321beac1d1f2df7f0d98241e0aaaecfb3bc1908222406ef365f972b00dc5a4a05b77f6f890,
  0x40136681374ef7be24ee129746824fb7a0f7647018112abbdd977e27663c4d02db0d5b195bb4bf0b50a13dcc23efc0776a406a3cbc8ef97228d3130d4a11c76f04650882c5517cef5f437f46030511311af6f7c98682c271752d0df1c263b4348e51acc7c25bb6baadf9d9d53f78bffedcfbeeafe9050309b25bdfc4b38292259585175efc55986004a10771bde34d85e99901d8b5c284,
  0x5d2984ba3bbdb125c407a48eb174bec41c00511d986a758da09b9842122d2a67bfe7bf211385480ace7862f96643b4a29696c6edb600bf156c127ba6f812348a4148cadc1bedfc2cd883147b0766d77a03722a2fb2b39b3077e1c883ae81459766f7fbbf7302c6240035ddafd7f144048304a536e3aef12541a06123b37af9fc3119611203cbdb9fdf9e2baf892c32b43779bf214ce,
  0x3a750535ed7df6bbbf8208cfbc30bf6dfdfdc46b6a2464a2d58d60ce5303520b2b376dd460c13829d375535b6d9f6e91a2b4ac95d939c557c38810bb8d35f4fd2893b821553b6d8fa033ed041be46badb713844008470cba672c818cc770d126e2b8d76adf607c189a4af786a30835c162fa552d7bb1bcbec0425ee50334be0c74ad6033846fcef65133905c443a3b6dee03c6,
  0x821a8eae148cbee348a20e2937771eee850802c312cb7593f90b0002412cbf939ef619c5c144552768cdda290208791630d9d9bc4c92186625f75d7b5e611c0d50445b5a9efd188a5e1b509931c6ef10e08444922dae0cbf2b461168aa94719e77a2420e06818cf8d6f3f843b01284a2d66b237c15b0915d6e5a7c0ffe7e34242a582ebbcbe8ccf9498576e35de9702c,
  0x236d48a9b5b05ffe4535340ceae184dddbf1d131190447de151a20d056102892977192d66a85369b36b80784084600937397df151c0a5260203d8eb8e85023aadd4f5d2df7ba2f0d40c090996adb7df01a28b18057b997bddfc692e042b91bd9cffb8e2abea04324546fabcd073bb048126242b64dc16112def94d9ab6b87aaaffc13e700bb3ab6b7a046094d9534b653d7dc216,
  0xa2350d09bcf7f10dc507255093b3dcf7083ec46d279a15ba077bc842870459b5a6fc6381921161a41e8f81d705a1803537a776f81d70ea15027633b9bb7e08d9b00686cddea5f177470664b2641f976ef78280e0265638ceccfbe058d479e188c759f6f806c39230c991eb778f449b0222940872197beb12200ee00b55eab700482340e24e5cbbdde10dc0089a2a06ebd6da286,
  0xcf4de7f9796ffadeedcf3bdfbbf8afbb58d1dcd2f6f7db6fafdf7e188b5ea7fbfaaf6bf9c82a2b0a41bbef1908050801edf1ebcebef92004a1b02695f9bddf8c38c4091906b39dcfe0a724224e1a922adfbf8c20012893a54de994452882c48dc9731ef82ce1e81005be74fb7d09924032c46cb2fbccfa0501000a85b8b8b7f06d2684836a15eee87e24604220021b4bdbbf848c000cd3962adc7bdfc564,
  0x24625364e26db66120460c90d47badedf82044006a768dbfa3ef146edc1646133ddbb44b010223348b47dae7c519d01d52c1969a5ef6fe1318823281c767d7b3e051019a2d42157431421210c9d6e97cfbf0588243e21d77acdedfc1050506055b9bbb1f1472ac96d5315b1b73c210336db0d2ddc35fbc21d97911c28f57408fc1643146a4317635d9aa14426a6c72afdd5afc,
  0x180160858ef1d9f8ce00f0819774dc1f056e49516296534dafbe18a8da55d23d4751efc607154568237d7c100291fb5d16dc2db4a975bbfc40b436945bb8db8998c085a9046b5db5ef9d0d90001c2baca7dded142228c42951cbb1b7e230029901b75dacee8cd98608b853dfaeddfaf059960a329b2ede5bd789010256ae24c3def5ee12e60ca30ac8ac1f4a4f0332be40d59d6824e,
  0x2020166571bcc0dc0b23441d9d59dd8190308d2d36b4e5cf02c3092ac217727607f9e1136976270fdbf7b8064822955738f7bda9e03345759a24f5a6c9e310858ac0d765f4720c40409d825d8b9b088460aad5688b6f36c4309e6a89058b3dcf0b2fa4306c5394deb7d01dd8201112969f7e8617220e2d19c99ffb80c084342de2f2af7df8076d0908b4782ef77a186,
  0x68aa528db14a8a880310a4564d76d6ef40699224142d9bf1f0861a1b9526d7baf5f32f20a003249a6d6e9c8cd5ba552827042abefc64431d90e25ae7373f2aabef009a0881b7af2e01a15242410793ef78c2f4446930b59b79de7016106886861bd5f7db22765051a1995b1ba9a8ccb4008615198931439101d6c5f316fd703dfd3550a244ccae328f5ff92d32d57874787c5c,
  0x3410acaccc73f5c0ae70a468308ca5f06e0a8234ddcd61d3df06ee086087494d8afc4718f46821b95e0a4863cc653d9ef80a0bd201735cbef6efbf8cfd7e0c01115b9d6e53df0c841c16985a4ce24c18216174a6a70f452a113014a5e7fcbf03a8402829091d99b7f135900094249c3de7e2a0387c9948b2edbbcfe0730d3849377659ff36fa0990a87df0b6377fb0f7f76,
  0x40521e68b373ddfdf0661b192842e5cb82509c4936334bedf67c32c20a0254146efb40b8508d3945a6cf7902d812101cbbce3e6fbe831d4b899a916e5cf7a218138181aece8df88ce530306dc956d5f9113e9ac972cd62e7bb720133a3b462edeb3fafe11af80956f6ee5d3f708780ac82467bb71f9039a380d56d6c70eee2440802c66d06f17e84c80060cbab2379efae322,
  0x2984a5903deaf9198c4d84c6853af737043804d273407cbc03b12069536b3d39f7b04ee480452141da71268ec41c3564bafdb7e0ccd6140614dbfa3cfc33b02a6245bad96ff6d944d3254c2bc9b9fe63f0560c820a7338f773bbc00f885660e8f7f7e331523b230073d7fbebf16d96f410b4b656b5e9f82d5f840c62b7d3dba257bb0088ad3874e2b11a8a444b4c38ee5dfc82e,
  0x188a989326b3e7e043a7600b34d5a518cadf801a89293a59ccf0ad090d975d5c79cd3ef890c0060c4839b9f08cc2788e83620ef6fe138434184205dde7df8489a0f655af84fcf3e7a530e81a99ace7b99df380b0006a69acb96dec14299c10ba8dfbfe722986861536f6f7677dc01dcf31954c99bdfb7c0770824226b1f3db7c86ce0f0dd34aefb901653cd0a7093b85c6d0,
  0x729e386d9f91ee7c37f2eced6076bece9dc7821b00a23524d91be2e0a280ac45dc7778096be462318cd66f3defa4388a14255ace76bdf8281691a2866b6bbdfbe0a871a832a9e4d9bcbe0b1dff364c918f6d37787ea40959b6edb9c7e08283436aa7a82e7b8621412cb148cee73e23abf794296206ceeefe2bfefba0ca30a6437deadf05a2120b194739833f85452c55f98eaaae6be199e,
  0x7e150921d6f6cf729fcfb2249c05bbc3aae14c2ec51b857afeece7754faebf85446062ed86a7190904087234352f706c514e3d3523f3a6f5bfdb4297b46754f1b7af00a12041a3768d717c0a740341654bdae7bdf1664a025167624ded7e128e02ac206db7a9f853c508476559b95bc04d050a18944b74777c240094400d769decf007210109a61a58f68182ca369576aaccdc7c05c,
  0x5801b5266a9ef990a4c16c6445edb977b7423fdf88711d6637bd32cb163a161440dd5575c7df20382954835ed50301050a0c45d5f6c196dc24565da0773dddf0ab754c428289cced3c59fc136a6a1ba8d53d2bc002a951a226f33b006811974d8df7ad3ef886e672849aac74ddefbd57557d908501699d56ef86ec1c00115516c2d862eda8401637ff7b78edefb7f882a0ac34fbddf2c00,
  0x88055057ce572dfc10a014e5b2ed7fdafe3c0a742c50621bd239f109814a3abc69e5df44988011aa936f3efafc81d8326657ffb3ab7de883588350b45eafb9df448e4003358153be97cf2a14820add537d3f295dcc042e28a9aafbe7cb559fe05e631a3373aafa057bb85f9db07ad7882ffa8041a62ba9ad77be700dd0d9a2ca98eaef7113f719034c6373f7032142d66a60bcfaf80c,
  0x8a75b1974ae3eca62bea040403a2dcabbc6e2012556c8a666f682395c060356eb3dc1c7d880ca8d34174eef7b811f81a120c34e95e7871c000c428a2d938440c4398875acd81580136a8455db9f2f80cf848955396f9c35191ddacd658e97bb7304000f9569a3a5dac21a14414c393bbb072010c2ca33952def429081b0a972e4be6f7e0304068062479f77b3f1936,
  0x702a51caca78ceef8860082208b94cf6cf826010301f251574dfc11f9f1920ca6ad41ca7ebec6ac8aa359259ce8e3864b1ce9955c7358339a0cb0d6533c7c03a0100a5599dd2cd706588025b2519bb4bd0c6f058a1b9a26f6eba0240ba9ea53b74fbb9404c04df0dd8b95dd1b5b8725251301bbbbf29b0c0b090d4e19c12487355f0662767ddf81c451046839a739ebe24c,
  0x6008a4dad61ef80b4e01111c5d5de4c6810426cad297bb9e610d80084b5eb9b33990570810329ce75bd7edc05f1850ad4f57ac374058082a0263bb6c5c111a088d570d5f3c7b8171414035ad8dd74e0a8210484ae71ca7382d8061c71eebb8c7aef02c1646d0ea9d4fee41afe082011aa946bf60ceb10c098c5bfcbebbf1a821402ec665ec7af9e070403a2490c6bffbd16e8,
  0x82e3b0ef2dade00392d5935cb675cf7ce6be0294159267b9eeefcc2e350d9849cd773dbf820b8044231db14ffc1b380d58b99697bb9e6148c04a866c955dc710cca1446368b5767dfc90820112186f5e5ce0520f40a3dbd4ef7e81c60074c187d23d3df0c4362688f13c3b9f7d04e0293637759ceeede4198229242cb07b93f1325006a43545db413f3840087bb51af3e08dc,
  0x12809e3bfd2fd77e9578bd90e2e40573677dbf8601380d0aef2f79d81b40784b86175babefde1518e0053afb474df849847032b252a7de3e800480299d092e67de31dc7001ffd272ee7c6ad7e0c473e8ef3f6d78f702ca281a28c3562c376192590aa51ddef0036fc6158710f33abef7de03604104859a2a5db8c80223c0e6c58f7dfb7046806c6a24bd4f3d6fc50e143492cbd9e4fcfcf02c,
  0x3c063150e5e7b9f46022a01cc3b7af7c0b220058553329976c964aac004b85d678182840a026205cfb8640424d0221467dc2d430f54a8773bb8fb771a19100ad9e08cef677924d4868cea93bd77d702206824e45362a79d12e60091ccb19d2e9e0320818231db71eefcf84224020cd32e9f7e133331318966ed7a1aacaf702e48e63fb903bb816c911a8cdedbef0266,
  0xf950ee18b4f72bd0640030c9c44edfeea71270204989aa2f3c7d3f80805152a139d27bc0bb07d098b0dd2f73834b802151028b1d0f7c0b6020b4f8b9362f8e02425040618ee7cfa1040b129947b0eaef05b1718b868c9176fc2656d1d352b2619f16c732a170191ddebe84cbb1326984f6f4876a2043261ade47be42a2c82b422dd8f26893b0022a11436676871c,
  0x1be169361ee3f5f80800850c4425dabef409f00044b229254e3c6700124100e3bcf0fdf1398400824f6a3ef9b098122c568d476c9d2ab6000801bbc791d6f8b8243806d6938ebee127300013b6db9f3dfa0320832161a2538f8180cb50091991d3dc568c02c729de9b8f7c204496e2ecc3d79d3c1c04a06509557b5ee04140b5242b5a7bc77c0c1800622d6bb8f7c194,
  0x2008410cab380f23b5e9dbb063a70ca309092829b6ebbbf087e0806a8abaedc5777e05800036ae095ec67e36042d08aaf15e79af817800ae4ae7216779c01011a05065cdf9fc801411d2196d3bb7d00142144ca5eeddb401008026c176f5cfc28706249d26accedee1fdbec1415444d54ef7cf902910412a3a29e781b55010165606ddc06086019907263bdf860,
  0x282230a6eb1b1cae0980264ad534b97168e0420092c9ec6ef7f88868801a446b99bef05a00810161a45d0cad108420bad59d8c3aa03105252f3636bee131828b5445532c3022a315340da7ef3c50410848c6ca6d113802848ac76c6dca82bc42e46d1370d577df8601202a89ab599d7ee10002124191eed862e27182bcf1eb3f776f3007810289ad0f63da00,
  0x9314ddb76e73e3f78a81214a55a26bedbcf8401b0b253675edc7bc14e00878335ce1735f778a9bc40221558ef3df78d1842199372dcbbd97c5ca02e4e6ca47bb3778360cd3a944a673798a0328932adefc6f7013cc0000259701b3f386581979144eb93d786709305597f30ff37e06a9fa950015b7dbd2a7f57f32a285b301b3e23018ad60c94d36e0c2420091b593b30a5c,
  0x40245349c11d7bc52c0b4056ef3a77bc05c018ba03586ebaef771200122c112c7305fc510cb87172565ef20a8e0dbca0b28bcee79f84a4492a1513b9d4f31880a02a4c439073e28c5c2340f9daa6d93f5ee8d9caa921c6d9bbefca3e74d0accb4896f4db84cd560d333f1f3fed1fcc0741491a31b6959f46f010296d6d3a8fcf2035090140a1b1667c89a7801f9b5b2f72870e,
  0x1477012291cd81c20c9c89b261cb9df05361b86a946b7bdcdd9f9fdc8e395095cd357defd5debe601802b2436aef2c0d924c48a6aa6f7da010c082e037531b9f82884004a8b4c9e7be4872008010ea61ede15290041b61c659aba5b04c859162d3dcaec9849a17e0349cf37e021c63b32f65df5c49fec20501a29546fbaf826929844c2ec8ea7df6c8c02a96006dababef38b38,
  0x40482de974ef5bf08001a93a1aa3b9d1ea240840a524d7b35060000090b9520f9f2b9e01032add975cef7c4059c00389bcd7c220a1005e64cdcf9ee8700e80b1515abb8be1481c154a203b5af82e8051673aa17beea65aa5f04134ba9932d42b0e009200daf183df2d60700614d6dbbd91734460b740a9f9d041244824c7570f8001a501aa0272f79466,
  0x20582536e19baaf06c00dc0950b3bcbc785800005b0bf3cf67770c204a0b26ca0333c3ad40341595d9332bb7c2b00015a02adcaeaf74140003d31a11e43e035d00120267336b2da9c26058094282b6b6dcf610000316144e71bdbc0610185cb12739dddcf036001f47b92fb8be9f84fdc201092544765d02de08086f131bd773a3c2c000a414b2c5e713ef82000a2431432f21c00,
  0x14240038ef1f0c00404e16f13b3dbd07018b4903776b576563080e5d0c4f73ffcf18bf181181a958b8f4ef83460020284c7235beec1c000490088a73d73dfc60016846c176d4bb7836b0c86b12375b1b97dc2860054012bb2673bd0d40086c66a62e5e3bdde5fdd01d5484eee5f71442c02118488572cee0ac18d7c745dc916d033008405b8b96f76f71c32a0ad28a6d993d9f7d260,
  0x24911c23655defb7e0b4022a811ab26feebf8400290a545fdd6dbb7dfeaaabe21902b35db775eb0402561295839f72fbf7c5871a10199372569aefc1c11236922376c7bdf20e60080a2948f3635c2e601030af896dbcf67bc2048bf019584ddebf884]

def generalWords : Nat → List Nat
  | 0 => general1
  | 1 => general2
  | 2 => general3
  | 3 => general4
  | 4 => general5
  | 5 => general6
  | _ => []

def triplesWords : Nat → List Nat
  | 0 => triples1
  | 1 => triples2
  | 2 => triples3
  | 3 => triples4
  | 4 => triples5
  | 5 => triples6
  | 6 => triples7
  | 7 => triples8
  | _ => []

end E19V3HintData

namespace E19V3FixedBanks
open E19ProceduralCensus E19LayerWitness E19AutomaticExtension
open E19V3HintData E19PhysicalPages

def allCandidates (p : Family) := E19RowOrderHints.choices p

def triples (p : Family) := (allCandidates p).filter (fun x => (points x).length == 3)

def crossed (p : Family) := (allCandidates p).filter (fun x =>
  (points x).length == 4 && p.all (fun y => (x &&& y) != 0))

def hasThree (p : Family) : Bool :=
  p.any (fun x => p.any (fun y => (x &&& y) == 0 &&
    p.any (fun z => ((x ||| y) &&& z) == 0)))

def noMatching (p : Family) := (triples p).filter (fun x => !(hasThree (x :: p)))

def build (eligible : Family → List Nat) (words : Nat → List Nat) : Nat → Pool
  | 0 => [[]]
  | n+1 => E19RefinedRowHints.step eligible (build eligible words n) (words n)

def generalSix := build allCandidates generalWords 6
def tripleSix := build triples triplesWords 6
def tripleEight := build triples triplesWords 8
def crossedSeven := E19RefinedRowHints.step crossed tripleSix quad7Words
def ninthParents := tripleEight.filter (fun p => !(hasThree p))
def nonmatchingNine := E19RefinedRowHints.step noMatching ninthParents nomatch9Words

def Painted (bank : Pool) := ∀ p ∈ bank, HasTwelve p

def sixCheck : Bool := (generalSix.length == 4823) && E19UnaryPalette.check sixColors generalSix
def sevenCheck : Bool := (crossedSeven.length == 455) && E19UnaryPalette.check quad7Colors crossedSeven
def eightCheck : Bool := (tripleEight.length == 5519) && E19UnaryPalette.check tri8Colors tripleEight
def nineCheck : Bool := (ninthParents.length == 599 && nonmatchingNine.length == 810) &&
  E19UnaryPalette.check nomatch9Colors nonmatchingNine

theorem six_of (pass : sixCheck = true) : Painted generalSix :=
  E19UnaryPalette.sound (Bool.and_eq_true_iff.mp pass).2

theorem seven_of (pass : sevenCheck = true) : Painted crossedSeven :=
  E19UnaryPalette.sound (Bool.and_eq_true_iff.mp pass).2

theorem eight_of (pass : eightCheck = true) : Painted tripleEight :=
  E19UnaryPalette.sound (Bool.and_eq_true_iff.mp pass).2

theorem nine_of (pass : nineCheck = true) : Painted nonmatchingNine :=
  E19UnaryPalette.sound (Bool.and_eq_true_iff.mp pass).2

end E19V3FixedBanks

namespace E19V3GeneralSix
open E19ProceduralCensus E19CensusInduction E19CensusAdvance E19LayerWitness
open E19Unordered E19PaletteTransport E19PrunedTail E19V3HintData E19V3FixedBanks

abbrev bank := build allCandidates generalWords

def regularity : Bool := (List.range 6).all (fun j => (bank j).all regular)

theorem represented {k : Nat} (good : ∀ j < k, ∀ p ∈ bank j, regular p = true)
    (rows : Family) (legal : Legal rows) (distinct : rows.Nodup) (size : rows.length = k) :
    ∃ p ∈ bank k, Equivalent 12 rows p := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => exact ⟨[],by simp [bank,build],equivalent_of_perm (List.Perm.refl _)⟩
    | cons m old => simp at size
  | succ k ih =>
    cases rows with
    | nil => simp at size
    | cons m old =>
      have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      have oldND := (List.nodup_cons.mp distinct).2
      have smaller : old.length = k := by simpa only [List.length_cons,Nat.succ.injEq] using size
      obtain ⟨p,member,iso⟩ := ih (fun j hj => good j (Nat.lt_succ_of_lt hj)) old before oldND smaller
      obtain ⟨x,hx,matched⟩ := visit iso oldND legal (good k (Nat.lt_succ_self k) p member)
      have keep : x ∈ allCandidates p := List.mem_eraseDups.mpr
        ((List.mergeSort_perm (candidates p) (fun a b => decide (a ≤ b))).mem_iff.mpr hx)
      obtain ⟨q,hq,rel⟩ := E19RefinedRowHints.covers allCandidates (generalWords k) member keep
      exact ⟨q,hq,E19Unordered.trans matched rel⟩

theorem rankComplete (packed : regularity = true) (colors : Painted generalSix) :
    E19PartialChild.RankComplete 6 := by
  intro rows geometry count
  have good (j : Nat) (hj : j < 6) (p : Family) (hp : p ∈ bank j) :
      E19CensusAdvance.regular p = true :=
    List.all_eq_true.mp (List.all_eq_true.mp packed j (List.mem_range.mpr hj)) p hp
  obtain ⟨ordered,perm,legal⟩ := E19CensusOrder.arrange geometry
  obtain ⟨p,hp,equiv⟩ := represented good ordered legal (perm.nodup geometry.distinct)
    (perm.length_eq.symm.trans count)
  obtain ⟨q,code,related,passed⟩ := colors p hp
  exact ⟨q,code,E19Unordered.trans (E19Unordered.trans (equivalent_of_perm perm) equiv) related,passed⟩

end E19V3GeneralSix

namespace E19V3FixedCoverage
open E19ProceduralCensus E19CensusInduction E19CensusAdvance
open E19Unordered E19PaletteTransport E19V3HintData E19V3FixedBanks

def Represents (b : Pool) (original : Family) : Prop :=
  ∃ p ∈ b, Equivalent 12 original p

/-- The geometric gate supplies the transferred candidate. The packed
permutation and its address are independently checked by the fixed bank. -/
theorem lift {old : Family} {m : Nat} {parents : Pool} (eligible : Family → List Nat)
    (words : List Nat) (prior : Represents parents old)
    (transfer : ∀ p ∈ parents, Equivalent 12 old p →
      ∃ x ∈ eligible p, Equivalent 12 (m :: old) (x :: p)) :
    Represents (E19RefinedRowHints.step eligible parents words) (m :: old) := by
  obtain ⟨p,member,rel⟩ := prior
  obtain ⟨x,accept,matchRows⟩ := transfer p member rel
  obtain ⟨q,hq,edge⟩ := E19RefinedRowHints.covers eligible words member accept
  exact ⟨q,hq,E19Unordered.trans matchRows edge⟩

theorem lift_visit {old : Family} {m : Nat} {parents : Pool} (eligible : Family → List Nat)
    (words : List Nat) (prior : Represents parents old) (nd : old.Nodup)
    (legal : Legal (m :: old)) (packed : ∀ p ∈ parents, regular p = true)
    (gate : ∀ p ∈ parents, Equivalent 12 old p → ∀ x ∈ E19LayerWitness.candidates p,
      Equivalent 12 (m :: old) (x :: p) → x ∈ eligible p) :
    Represents (E19RefinedRowHints.step eligible parents words) (m :: old) := by
  apply lift eligible words prior
  intro p hp iso
  obtain ⟨x,hx,matched⟩ := E19PrunedTail.visit iso nd legal (packed p hp)
  exact ⟨x,gate p hp iso x hx matched,matched⟩

theorem initial (eligible : Family → List Nat) (words : Nat → List Nat) :
    Represents (build eligible words 0) [] :=
  ⟨[],by simp [build],equivalent_of_perm (List.Perm.refl _)⟩

theorem next_triple {old : Family} {m k : Nat}
    (prior : Represents (build triples triplesWords k) old)
    (transfer : ∀ p ∈ build triples triplesWords k, Equivalent 12 old p →
      ∃ x ∈ triples p, Equivalent 12 (m :: old) (x :: p)) :
    Represents (build triples triplesWords (k+1)) (m :: old) :=
  lift triples (triplesWords k) prior transfer

theorem seventh {old : Family} {m : Nat} (prior : Represents tripleSix old)
    (transfer : ∀ p ∈ tripleSix, Equivalent 12 old p →
      ∃ x ∈ crossed p, Equivalent 12 (m :: old) (x :: p)) :
    Represents crossedSeven (m :: old) := lift crossed quad7Words prior transfer

theorem keep_ninth_parent {old : Family} (prior : Represents tripleEight old)
    (matching : ∀ p ∈ tripleEight, Equivalent 12 old p → hasThree p = false) :
    Represents ninthParents old := by
  obtain ⟨p,hp,iso⟩ := prior
  exact ⟨p,List.mem_filter.mpr ⟨hp,by simp [matching p hp iso]⟩,iso⟩

theorem ninth {old : Family} {m : Nat} (prior : Represents ninthParents old)
    (transfer : ∀ p ∈ ninthParents, Equivalent 12 old p →
      ∃ x ∈ noMatching p, Equivalent 12 (m :: old) (x :: p)) :
    Represents nonmatchingNine (m :: old) := lift noMatching nomatch9Words prior transfer

def regularity : Bool := E19V3GeneralSix.regularity &&
  (List.range 9).all (fun k => (build triples triplesWords k).all regular)

theorem triple_regular {k : Nat} (h : k < 9) {p : Family} (hp : p ∈ build triples triplesWords k)
    (pass : regularity = true) : regular p = true := by
  have pieces := Bool.and_eq_true_iff.mp pass
  exact List.all_eq_true.mp (List.all_eq_true.mp pieces.2 k (List.mem_range.mpr h)) p hp

theorem six_original (colors : Painted generalSix) (pass : regularity = true) :
    E19PartialChild.RankComplete 6 := E19V3GeneralSix.rankComplete (Bool.and_eq_true_iff.mp pass).1 colors

theorem paint {xs : Pool} {physical : Family} (h : Represents xs physical) (all : Painted xs) :
    ∃ q code, Equivalent 12 physical q ∧ E19Packed.good 12 (q,code) = true := by
  obtain ⟨model,member,iso⟩ := h
  obtain ⟨q,code,related,checked⟩ := all model member
  exact ⟨q,code,E19Unordered.trans iso related,checked⟩

end E19V3FixedCoverage


namespace E19V3FixedBanks

set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem six_painted : Painted generalSix := six_of (by decide +kernel)

set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem seven_painted : Painted crossedSeven := seven_of (by decide +kernel)

set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem eight_painted : Painted tripleEight := eight_of (by decide +kernel)

set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem nine_painted : Painted nonmatchingNine := nine_of (by decide +kernel)

end E19V3FixedBanks
namespace E19V3FixedCoverage
set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem all_regular : regularity = true := by decide +kernel
theorem six_complete : E19PartialChild.RankComplete 6 :=
  six_original E19V3FixedBanks.six_painted all_regular
end E19V3FixedCoverage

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
below six have a direct five-color assignment. -/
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

def onlyThree (s : Nat) : Bool := s == 3

theorem triple_eligible {old : Family} (triples : E19TripleParents.Triples old) :
    eligible onlyThree old := fun m hm => beq_iff_eq.mpr (triples m hm)

end E19RestrictedCensus

namespace E19MatchingPatterns
open E19ProceduralCensus E19Unordered E19AutomaticExtension E19TransportExtension

def apart (a b : Nat) : Bool := (a &&& b) == 0

def hasThree (rows : Family) : Bool :=
  rows.any fun a => rows.any fun b => apart a b && rows.any fun c => apart a c && apart b c

theorem matching_iff {rows : Family} : hasThree rows = true ↔
    ∃ a∈rows, ∃ b∈rows, ∃ c∈rows, a &&& b=0 ∧ a &&& c=0 ∧ b &&& c=0 := by
  simp only [hasThree,List.any_eq_true,apart,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨a,ha,b,hb,ab,c,hc,ac,bc⟩
    exact ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩
  · rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩
    exact ⟨a,ha,b,hb,ab,c,hc,ac,bc⟩

private theorem eq_bits {f : Nat → Nat} {x y a b : Nat}
    (px : sameIncidence f x a) (py : sameIncidence f y b) (ab : a &&& b=0) :
    x &&& y=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  calc
    (x &&& y).testBit i = (a &&& b).testBit (f i) := by simp only [Nat.testBit_and,px i,py i]
    _ = (0 : Nat).testBit i := by simp [ab]

theorem matching_back {old model : Family} (edge : Equivalent 12 old model)
    (hit : hasThree model = true) : hasThree old = true := by
  obtain ⟨f,_,_,_,_,_,backward⟩ := edge
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := matching_iff.mp hit
  obtain ⟨x,hx,px⟩ := backward a ha
  obtain ⟨y,hy,py⟩ := backward b hb
  obtain ⟨z,hz,pz⟩ := backward c hc
  exact matching_iff.mpr ⟨x,hx,y,hy,z,hz,eq_bits px py ab,eq_bits px pz ac,eq_bits py pz bc⟩

def crossed (q : Nat) (rows : Family) := rows.all fun m => !(apart q m)
def crossedQuads (rows : Family) : Prop :=
  ∀ q∈rows, (points q).length=4 → ∀ r∈rows, q &&& r ≠ 0

end E19MatchingPatterns

namespace E19SmallTail
open E19MatchingPatterns E19TripleParents E19ProceduralCensus E19CensusInduction
open E19CensusOrder E19CensusBound E19AutomaticExtension E19LayerWitness

def Matching (rows : Family) : Prop := ∀ m∈rows, ∀ n∈rows, m≠n → m &&& n=0

def Target (old : Family) : Prop :=
  (old.length=8 ∧ Triples old) ∨
  (old.length=9 ∧ Triples old ∧ hasThree old=false) ∨
  ∃ q rest, old=q::rest ∧ rest.length=6 ∧ card q=4 ∧ Triples rest ∧ crossedQuads old

def Split (rows : Family) : Prop :=
  ∃ future old, rows.Perm (future++old) ∧ Matching future ∧ Target old

theorem geoSuffix {future old : Family} (geo : Geometry (future++old)) : Geometry old := by
  induction future with
  | nil => exact geo
  | cons m tail ih =>
    apply ih
    refine ⟨(List.nodup_cons.mp geo.distinct).2,fun n h => geo.bounded n (.tail _ h),
      fun n h => geo.size n (.tail _ h),fun n h r j => geo.linear n (.tail _ h) r (.tail _ j),?_⟩
    have bd := geo.budget
    change card m*(card m-1)/2-1+loss (tail++old)≤23 at bd
    omega

private theorem prepend (prefix : Family) {a b : Family} (p : a.Perm b) :
    (prefix++a).Perm (prefix++b) := by
  induction prefix with
  | nil => exact p
  | cons m rest ih => exact ih.cons m

private theorem raiseOne (prefix : Family) (a : Nat) (tail : Family) :
    (prefix++a::tail).Perm (a::(prefix++tail)) := by
  induction prefix with
  | nil => exact List.Perm.refl _
  | cons h rest ih => exact (ih.cons h).trans (List.Perm.swap _ _ _)

private theorem raiseTwo (prefix : Family) {a b : Nat} {old rest : Family}
    (p : old.Perm (a::b::rest)) : (prefix++old).Perm (a::b::(prefix++rest)) :=
  (prepend prefix p).trans ((raiseOne prefix a _).trans ((raiseOne prefix b _).cons a))

private theorem raiseThree (prefix : Family) {a b c : Nat} {old rest : Family}
    (p : old.Perm (a::b::c::rest)) : (prefix++old).Perm (a::b::c::(prefix++rest)) :=
  (raiseTwo prefix p).trans (((raiseOne prefix c _).cons b).cons a)

private theorem two {a b : Nat} (ab : a &&& b=0) : Matching [a,b] := by
  intro x hx y hy diff
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    first | contradiction | exact ab | simpa only [Nat.and_comm] using ab

private theorem three {a b c : Nat} (ab : a &&& b=0) (ac : a &&& c=0) (bc : b &&& c=0) :
    Matching [a,b,c] := by
  intro x hx y hy diff
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | contradiction | assumption | simpa only [Nat.and_comm] using ab
          | simpa only [Nat.and_comm] using ac | simpa only [Nat.and_comm] using bc

private theorem nonzero {a : Nat} (positive : 0 < card a) : a≠0 := by
  rintro rfl
  have z : card 0=0 := by decide
  omega

private theorem different {a b : Nat} (positive : 0<card a) (clear : a &&& b=0) : a≠b := by
  rintro rfl
  exact nonzero positive (by simpa using clear)

private theorem selectThree {old : Family} (geo : Geometry old) (has : hasThree old=true) :
    ∃ a b c rest, old.Perm (a::b::c::rest) ∧ a &&& b=0 ∧ a &&& c=0 ∧ b &&& c=0 := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := matching_iff.mp has
  have pa : 0<card a := Nat.lt_of_lt_of_le (by decide : 0<3) (geo.size a ha).1
  have pb : 0<card b := Nat.lt_of_lt_of_le (by decide : 0<3) (geo.size b hb).1
  have b1 := (List.mem_erase_of_ne (different pa ab).symm).mpr hb
  have c1 := (List.mem_erase_of_ne (different pa ac).symm).mpr hc
  have c2 := (List.mem_erase_of_ne (different pb bc).symm).mpr c1
  exact ⟨a,b,c,_,(List.perm_cons_erase ha).trans
    (((List.perm_cons_erase b1).trans ((List.perm_cons_erase c2).cons b)).cons a),ab,ac,bc⟩

private theorem counted (s : Nat) {rows : Family} {m : Nat} (hm : m∈rows)
    (eq : card m=s) : 0<ofSize s rows := by
  induction rows with
  | nil => simp at hm
  | cons h t ih =>
    rcases List.mem_cons.mp hm with same | more
    · subst h
      have key : (points m).length=s := eq
      simp [ofSize,List.countP_cons,key]
    · have positive := ih more
      cases hit : ((points h).length == s) <;>
        simp [ofSize,List.countP_cons,hit] at positive ⊢ <;> omega

private theorem small_size {rows : Family} (leg : Legal rows) (geo : Geometry rows)
    {m : Nat} (hm : m∈rows) (many : 9≤rows.length) : card m≤4 := by
  have limits:=geo.size m hm
  have prof:=profile leg
  by_contra h
  have pos:=counted 5 hm (by omega)
  omega

private theorem all_eleven {rows : Family} (leg : Legal rows) (geo : Geometry rows)
    (eleven : rows.length=11) : Triples rows := by
  intro m hm
  have limits:=geo.size m hm
  have small:=small_size leg geo hm (by omega)
  have prof:=profile leg
  by_contra h
  have pos:=counted 4 hm (by change card m≠3 at h;omega)
  omega

private theorem subsetTriples {rows old future : Family} (all : Triples rows)
    (p : rows.Perm (future++old)) : Triples old :=
  fun m hm => all m (p.mem_iff.mpr (List.mem_append_right _ hm))

private theorem crossed_tail {q : Nat} {old : Family} (quad : card q=4) (t : Triples old)
    (cross : ∀ r∈old,q &&& r≠0) : crossedQuads (q::old) := by
  intro z hz four y hy
  rcases List.mem_cons.mp hz with eq | prior
  · subst z
    rcases List.mem_cons.mp hy with same | other
    · subst y
      simpa using nonzero (a:=q) (by omega)
    · exact cross y other
  · have triple := t z prior
    omega

private theorem ten {rows old : Family} {q a b c : Nat} {six : Family}
    (geo : Geometry rows) (base : rows.Perm (q::old)) (leg : Legal (q::old))
    (size : rows.length=10) (nine : old.length=9) (t : Triples old)
    (chosen : old.Perm (a::b::c::six)) (ab : a &&& b=0) (ac : a &&& c=0)
    (bc : b &&& c=0) : Split rows := by
  have sixLen:=chosen.length_eq
  simp only [List.length_cons] at sixLen
  have t' : Triples (a::b::c::six) := fun x h => t x (chosen.mem_iff.mpr h)
  by_cases tq : card q=3
  · have p := base.trans (raiseTwo [q] chosen)
    refine ⟨[a,b],q::c::six,p,two ab,Or.inl ⟨?_,?_⟩⟩
    · simp only [List.length_cons];omega
    · intro z hz
      rcases List.mem_cons.mp hz with same | tail
      · exact same ▸ tq
      · exact t' z (.tail _ (.tail _ tail))
  have bound:=small_size leg (geo.perm base) (m:=q) List.mem_cons_self (by simp [nine])
  have lo:=((geo.perm base).size q List.mem_cons_self).1
  have quad : card q=4 := by omega
  by_cases sep : ∃ z∈old, q &&& z=0
  · obtain ⟨z,hz,clear⟩ := sep
    have remove:=List.perm_cons_erase hz
    have p:=base.trans (remove.cons q)
    have length:=remove.length_eq
    refine ⟨[q,z],old.erase z,p,two clear,Or.inl ⟨?_,?_⟩⟩
    · simp only [List.length_cons] at length;omega
    · exact fun m hm => t m (remove.mem_iff.mpr (.tail _ hm))
  · have p:=base.trans (raiseThree [q] chosen)
    have t6 : Triples six := fun m hm => t' m (.tail _ (.tail _ (.tail _ hm)))
    have crosses : ∀ m∈six,q &&& m≠0 := fun m hm apart =>
      sep ⟨m,chosen.mem_iff.mpr (.tail _ (.tail _ (.tail _ hm))),apart⟩
    exact ⟨[a,b,c],q::six,p,three ab ac bc,Or.inr (Or.inr
      ⟨q,six,rfl,by omega,quad,t6,crossed_tail quad t6 crosses⟩)⟩

theorem split {rows : Family} (geo : Geometry rows) (rank : rows.length=10 ∨ rows.length=11) :
    Split rows := by
  obtain ⟨future,old,perm,nine,_,full,_,matchRows⟩ := E19NineParent.decompose geo rank
  cases future with
  | nil => have e:=perm.length_eq;simp at e;omega
  | cons h rest =>
    have many : 9≤((h::rest)++old).length := by rw [←perm.length_eq];omega
    have shape:=E19TripleParents.tail full many
    have t : Triples old := fun m hm => shape m (List.mem_append_right _ hm)
    cases option : hasThree old with
    | false =>
      exact ⟨h::rest,old,perm,matchRows,Or.inr (Or.inl ⟨nine,t,option⟩)⟩
    | true =>
      obtain ⟨a,b,c,six,chosen,ab,ac,bc⟩ :=
        selectThree (geoSuffix (future:=h::rest) (geo.perm perm)) option
      rcases rank with tenLen | elevenLen
      · cases rest with
        | nil => exact ten geo perm full tenLen nine t chosen ab ac bc
        | cons j js =>
          have e:=perm.length_eq
          simp only [List.length_append,List.length_cons] at e
          omega
      · have n:=perm.length_eq
        have all:=all_eleven full (geo.perm perm) (n.symm.trans elevenLen)
        have sourceTriple : Triples rows := fun m hm => all m (perm.mem_iff.mp hm)
        have p := perm.trans (raiseThree (h::rest) chosen)
        have len:=p.length_eq
        refine ⟨[a,b,c],(h::rest)++six,p,three ab ac bc,Or.inl ⟨?_,?_⟩⟩
        · simp only [List.length_cons] at len;omega
        · exact subsetTriples sourceTriple (future:=[a,b,c]) p

end E19SmallTail

namespace E19FourParents
open E19CensusOrder E19RegisteredFresh E19TripleParents E19SmallTail E19MatchingPatterns

def Certified (rows : List Nat) : Prop :=
  ∃ model code, E19Unordered.Equivalent 12 rows model ∧ E19Packed.good 12 (model,code)=true

def Six : Prop := ∀ p, Geometry p → p.length=6 → Certified p
def Eight : Prop := ∀ p, Geometry p → p.length=8 → Triples p → Certified p
def Nine : Prop := ∀ p, Geometry p → p.length=9 → Triples p → hasThree p=false → Certified p
def Crossed : Prop := ∀ q rest, Geometry (q::rest) → rest.length=6 → card q=4 →
  Triples rest → crossedQuads (q::rest) → Certified (q::rest)

private theorem one (m : Nat) : Matching [m] := by
  intro a ha b hb ne
  simp only [List.mem_singleton] at ha hb
  exact False.elim (ne (ha.trans hb.symm))

private theorem restore {rows old future : List Nat} (p : rows.Perm (future++old))
    (matchRows : Matching future) (color : Certified old) : Restorable rows := by
  obtain ⟨model,code,iso,good⟩ := color
  exact E19RegisteredFresh.parent p matchRows iso good

theorem all_rows (six : Six) (eight : Eight) (nine : Nine) (crossed : Crossed) :
    ∀ rows, Geometry rows → Restorable rows := by
  apply E19RegisteredFresh.six_through_eleven
  intro rows geo lower upper
  by_cases early : rows.length=6
  · exact restore (future:=[]) (old:=rows) (.refl _) (by simp [Matching]) (six rows geo early)
  by_cases middle : rows.length=7 ∨ rows.length=8
  · obtain ⟨future,old,perm,rank,_,_,matching⟩ := E19NineParent.decompose_six geo middle
    exact restore perm matching (six old (geoSuffix (future:=future) (geo.perm perm)) rank)
  by_cases regular : rows.length=9
  · obtain ⟨s,perm,leg⟩ := arrange geo
    cases s with
    | nil => have n:=perm.length_eq;simp at n;omega
    | cons m old =>
      have n:=perm.length_eq
      have oldSize : old.length=8 := by simp only [List.length_cons] at n;omega
      have trip:=E19TripleParents.tail leg (by rw [←perm.length_eq,regular])
      exact restore (future:=[m]) perm (one m)
        (eight old (geoSuffix (future:=[m]) (geo.perm perm)) oldSize trip)
  have last : rows.length=10 ∨ rows.length=11 := by omega
  obtain ⟨future,old,perm,matching,outcome⟩:=E19SmallTail.split geo last
  have previous:=geoSuffix (future:=future) (geo.perm perm)
  apply restore perm matching
  rcases outcome with ⟨size,shape⟩ | ⟨size,shape,missing⟩ | ⟨q,r,rfl,size,four,t,meet⟩
  · exact eight old previous size shape
  · exact nine old previous size shape missing
  · exact crossed q r previous size four t meet

theorem registered (six : Six) (eight : Eight) (nine : Nine) (crossed : Crossed) :
    E19RegisteredPalette.H3 := E19RegisteredFresh.exact_H3 (all_rows six eight nine crossed)
end E19FourParents

namespace E19V3Eligibility
open E19ProceduralCensus E19LayerWitness E19AutomaticExtension E19V3FixedBanks

theorem all_iff {p : Family} {x : Nat} : x ∈ allCandidates p ↔ x ∈ candidates p :=
  List.mem_eraseDups.trans (List.mergeSort_perm (candidates p) (fun a b => decide (a ≤ b))).mem_iff

theorem triple_iff {p : Family} {x : Nat} :
    x ∈ triples p ↔ x ∈ candidates p ∧ (points x).length = 3 := by
  simp only [triples,List.mem_filter,all_iff,beq_iff_eq]

theorem crossed_iff {p : Family} {x : Nat} :
    x ∈ crossed p ↔ x ∈ candidates p ∧ (points x).length = 4 ∧
      ∀ y ∈ p, (x &&& y) ≠ 0 := by
  simp only [crossed,List.mem_filter,Bool.and_eq_true,all_iff,beq_iff_eq,List.all_eq_true,bne_iff_ne]

theorem matching_iff {p : Family} : hasThree p = true ↔
    ∃ x ∈ p, ∃ y ∈ p, ∃ z ∈ p, (x &&& y) = 0 ∧ (x &&& z) = 0 ∧ (y &&& z) = 0 := by
  simp only [hasThree,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    Nat.and_or_distrib_right,Nat.or_eq_zero_iff]
  constructor
  · rintro ⟨x,hx,y,hy,xy,z,hz,xz,yz⟩
    exact ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩
  · rintro ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩
    exact ⟨x,hx,y,hy,xy,z,hz,xz,yz⟩

theorem no_matching_iff {p : Family} {x : Nat} :
    x ∈ noMatching p ↔ x ∈ candidates p ∧ (points x).length = 3 ∧
      hasThree (x :: p) = false := by
  simp only [noMatching,List.mem_filter,triple_iff,Bool.not_eq_true',and_assoc]

end E19V3Eligibility

namespace E19V3PhysicalClosure
open E19ProceduralCensus E19CensusOrder E19CensusInduction E19CensusAdvance
open E19Unordered E19AutomaticExtension E19TransportExtension E19PaletteTransport
open E19TripleParents E19RestrictedCensus E19V3HintData E19V3FixedBanks E19V3FixedCoverage

private theorem sorted {rows : Family} (shape : Triples rows) :
    rows.Pairwise (fun a b => card b ≤ card a) := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons h t ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun m hm => Nat.le_of_eq ((shape m (.tail _ hm)).trans (shape h List.mem_cons_self).symm),
      ih (fun m hm => shape m (.tail _ hm))⟩

private theorem triple_original {k : Nat} (small : k ≤ 8) (rows : Family)
    (legal : Legal rows) (nd : rows.Nodup) (len : rows.length = k) (shape : Triples rows) :
    Represents (build triples triplesWords k) rows := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => exact initial triples triplesWords
    | cons m rest => simp at len
  | succ k ih =>
    cases rows with
    | nil => simp at len
    | cons m rest =>
      have lo : Legal rest := by cases legal with | extend h _ _ _ _ _ => exact h
      have shorter : rest.length = k := by simpa only [List.length_cons,Nat.succ.injEq] using len
      have oldND := (List.nodup_cons.mp nd).2
      have prior := ih (by omega) rest lo oldND shorter (fun a ha => shape a (.tail _ ha))
      apply lift_visit triples (triplesWords k) prior oldND legal
      · intro p hp
        exact triple_regular (by omega) hp all_regular
      · intro p hp iso x hx edge
        have transported := E19RestrictedCensus.transport edge legal.bounds (triple_eligible shape)
        exact E19V3Eligibility.triple_iff.mpr ⟨hx,beq_iff_eq.mp (transported x List.mem_cons_self)⟩

private theorem matching_eq (p : Family) :
    E19V3FixedBanks.hasThree p = E19MatchingPatterns.hasThree p := by
  have agreement := (@E19V3Eligibility.matching_iff p).trans (@E19MatchingPatterns.matching_iff p).symm
  cases l : E19V3FixedBanks.hasThree p <;> cases r : E19MatchingPatterns.hasThree p <;> simp_all

private theorem absent {a p : Family} (noHit : E19MatchingPatterns.hasThree a = false)
    (iso : Equivalent 12 a p) : E19V3FixedBanks.hasThree p = false := by
  rw [matching_eq]
  apply Bool.eq_false_iff.mpr
  intro h
  have bad := E19MatchingPatterns.matching_back iso h
  simp [noHit] at bad

private theorem smaller_missing {m : Nat} {old : Family}
    (noHit : E19MatchingPatterns.hasThree (m :: old) = false) :
    E19MatchingPatterns.hasThree old = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := E19MatchingPatterns.matching_iff.mp hit
  have fail : E19MatchingPatterns.hasThree (m :: old) = true :=
    E19MatchingPatterns.matching_iff.mpr ⟨a,.tail _ ha,b,.tail _ hb,c,.tail _ hc,ab,ac,bc⟩
  simp [noHit] at fail

private theorem size_eq {f g : Nat → Nat} (gf : ∀ x,g (f x)=x) (fg : ∀ y,f (g y)=y)
    (fix : ∀ x,12≤x → f x=x) {m n : Nat} (bounded : m<2^12) (paired : sameIncidence f m n) :
    (points n).length=(points m).length := by
  have moved : move g m=n := by
    apply Nat.eq_of_testBit_eq
    intro v
    rw [move_bit gf fix bounded]
    simpa only [fg] using paired (g v)
  rw [←moved,move_size gf fg fix bounded]

private theorem pull_zero {f : Nat → Nat} {x y a b : Nat}
    (px : sameIncidence f x a) (py : sameIncidence f y b) (zero : a &&& b=0) :
    x &&& y=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  calc
    (x &&& y).testBit i = (a &&& b).testBit (f i) := by simp only [Nat.testBit_and,px i,py i]
    _ = (0 : Nat).testBit i := by simp [zero]

private theorem crosses {rows model : Family} (iso : Equivalent 12 rows model)
    (bounded : ∀ m∈rows,m<2^12) (cross : E19MatchingPatterns.crossedQuads rows) :
    E19MatchingPatterns.crossedQuads model := by
  obtain ⟨f,g,gf,fg,fix,_,backward⟩ := iso
  intro q hq large r hr disjoint
  obtain ⟨a,ha,qa⟩ := backward q hq
  obtain ⟨b,hb,rb⟩ := backward r hr
  exact cross a ha ((size_eq gf fg fix (bounded a ha) qa).symm.trans large) b hb
    (pull_zero qa rb disjoint)

theorem six : E19FourParents.Six := E19V3FixedCoverage.six_complete

theorem eight : E19FourParents.Eight := by
  intro rows geo count shape
  exact paint (triple_original (k:=8) (by decide) rows (ordered_legal geo (sorted shape))
    geo.distinct count shape) eight_painted

theorem nine : E19FourParents.Nine := by
  intro rows geo count shape noHit
  cases rows with
  | nil => simp at count
  | cons m old =>
    have legal := ordered_legal geo (sorted shape)
    have lo : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
    have oldND := (List.nodup_cons.mp geo.distinct).2
    have rank : old.length=8 := by simp only [List.length_cons] at count; omega
    have prior := triple_original (k:=8) (by decide) old lo oldND rank
      (fun a ha => shape a (.tail _ ha))
    have kept := keep_ninth_parent prior (fun p _ iso => absent (smaller_missing noHit) iso)
    apply paint (xs:=nonmatchingNine) _ nine_painted
    apply lift_visit noMatching nomatch9Words kept oldND legal
    · intro p hp
      exact triple_regular (k:=8) (by decide) (List.mem_filter.mp hp).1 all_regular
    · intro p hp iso x hx edge
      have transported := E19RestrictedCensus.transport edge legal.bounds (triple_eligible shape)
      exact E19V3Eligibility.no_matching_iff.mpr
        ⟨hx,beq_iff_eq.mp (transported x List.mem_cons_self),absent noHit edge⟩

theorem crossed : E19FourParents.Crossed := by
  intro q old geo count quad shape cross
  have order : (q :: old).Pairwise (fun a b => card b ≤ card a) := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,sorted shape⟩
    intro v hv
    change (points v).length ≤ card q
    rw [shape v hv,quad]
    decide
  have legal := ordered_legal geo order
  have lo : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
  have oldND := (List.nodup_cons.mp geo.distinct).2
  have prior := triple_original (k:=6) (by decide) old lo oldND count shape
  apply paint (xs:=crossedSeven) _ seven_painted
  apply lift_visit E19V3FixedBanks.crossed quad7Words prior oldND legal
  · intro p hp
    exact triple_regular (k:=6) (by decide) hp all_regular
  · intro p hp iso x hx edge
    have oldShape := E19RestrictedCensus.transport iso lo.bounds (triple_eligible shape)
    have four : (points x).length=4 := by
      obtain ⟨f,g,gf,fg,fix,forward,_⟩ := edge
      obtain ⟨n,hn,pair⟩ := forward q List.mem_cons_self
      have hn4 := (size_eq gf fg fix (legal.bounds q List.mem_cons_self) pair).trans quad
      rcases List.mem_cons.mp hn with same | inside
      · exact same ▸ hn4
      · have hn3 : (points n).length=3 := beq_iff_eq.mp (oldShape n inside)
        omega
    have newCross := crosses edge legal.bounds cross x List.mem_cons_self four
    exact E19V3Eligibility.crossed_iff.mpr
      ⟨hx,four,fun y hy => newCross y (List.mem_cons_of_mem x hy)⟩

theorem registered : E19RegisteredPalette.H3 := E19FourParents.registered six eight nine crossed

end E19V3PhysicalClosure

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := E19V3PhysicalClosure.registered
