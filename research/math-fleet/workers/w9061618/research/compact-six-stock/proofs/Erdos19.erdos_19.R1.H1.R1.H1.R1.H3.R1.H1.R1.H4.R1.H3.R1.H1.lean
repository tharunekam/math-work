import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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

namespace E19ExactPartialChildren
open scoped BigOperators

def H1 : Prop := ∀ (P : Finset (Finset (Fin 13))) (S : Finset (Fin 13)),
  (∀ A ∈ P, 2 ≤ A.card) →
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ A ∈ P, A.card ≤ 5) → S.card ≤ 12 →
  (∀ A ∈ P.filter (fun A => 3 ≤ A.card), A ⊆ S) →
  (∑ A ∈ P.filter (fun A => 3 ≤ A.card), A.card.choose 2 - 1) ≤ 23 →
  (P.filter fun A => 3 ≤ A.card).card = 6 →
  ∃ c : P → Fin 12, ∀ A B : P, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (P : Finset (Finset (Fin 13))) (S : Finset (Fin 13)),
  (∀ A ∈ P, 2 ≤ A.card) →
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ A ∈ P, A.card ≤ 5) → S.card ≤ 12 →
  (∀ A ∈ P.filter (fun A => 3 ≤ A.card), A ⊆ S) →
  (∑ A ∈ P.filter (fun A => 3 ≤ A.card), A.card.choose 2 - 1) ≤ 23 →
  (P.filter fun A => 3 ≤ A.card).card = 9 →
  ∃ c : P → Fin 12, ∀ A B : P, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem six (complete : E19PartialChild.RankComplete 6) : H1 := by
  intro P S minimum linear upper sites inside paid rank
  exact E19PartialChild.solve_partial complete P S minimum linear upper sites inside paid rank

theorem nine (complete : E19PartialChild.RankComplete 9) : H2 := by
  intro P S minimum linear upper sites inside paid rank
  exact E19PartialChild.solve_partial complete P S minimum linear upper sites inside paid rank

end E19ExactPartialChildren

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

namespace E19CompactSix
open E19ProceduralCensus E19CensusAdvance E19CensusOrder E19PhysicalPages E19PaletteTransport

set_option maxRecDepth 240000 in
def witnesses1 : List Nat := [
  0x0]

set_option maxRecDepth 240000 in
def witnesses2 : List Nat := [
  0x3f,0xf,0x3]

set_option maxRecDepth 240000 in
def witnesses3 : List Nat := [
  0xb2db2db2d,0x924909,0x109,0x12db2d,0x1,0x16cb6d95da55,0x0,0x24924924,
  0x4924,0x2d95da55,0x924,0x0]

set_option maxRecDepth 240000 in
def witnesses4 : List Nat := [
  0x56d2bcef7bd6d2bcef7adaf7,0x12298c6,0x0,0xd,0x0,0x158d6f5bd6b28ceb76deb5ac8b34deb5aca75,0x2518ca318c8b18c8a5,0x5,
  0x1b5a85ad,0x0,0x0,0x46318ca328c63289631914b18c8a5,0xa58c8a5,0x0,0x15,0x0,
  0x251948d2298d2298c6,0x6,0x118c63128631094b189425,0x0,0x2f5b4af3bdef59da55b4af79de9764e12bd6c4a5d1459cd76b9f7,0xb1894a5,0x0,0x94652ada568d65194af5b12c5a9a5191aed74a3229af2,
  0x0,0x9465294652946329465234a32944d28ca52,0x0,0x5ef29def7ada579de97bd6c4ba2976b9f7,0x0,0x46528ca528c65194a5194a328ca52,0x11948d194a268ca52,0x0,
  0x0,0x5631ad6b5ad625ad6314d6adac6b5a9535,0x129465294652946528ca52,0x2518ca52,0x0,0xc81288a2ce66b9f7,0x8ca52,0xad631ad5b5a85ad,
  0x0,0x25129af2,0x118d6b18d6b5ac6b5ac6b5,0x0,0x0,0x0,0x6b9f7,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]

set_option maxRecDepth 240000 in
def witnesses5 : List Nat := [
  0x77e9d7b77,0xefab5ebd5af5ddb772f60c3df5ebd5aeede,0x1b,0x15addbb75adddb76ee56ad76ddbad6eedbb67cd1fba7eb9ab16cf9a3f74f9f,0x346eb1a3668d1a,0x0,0x0,0x1f,
  0x6,0x3a6ad5837efb7ab7dbb7d3a74c183a74e997a74d4f7060df46ddbe9ab56fdf6caf4cbd3a6053d32e5e8e2160491ed9fe9d3542df1cacce9314e5e982df4e90a3cc,0x366fb86b5eaba7edd7ad62ddd3fd3a6b85b2395d96ebebad62ddbae6ac1f3fd3a2f616eb5bb75ec74,0x10a156ac1b56ad5ab5060d0a1420d0a142,0xb76cd56ac7ed9fb75ab5bb76cfdbb668f9f347eddb347cf9f,0x77e9d35ead9bee95dbd2f29c7972f4e9d35c2d91cfed9891c74e9ab7f4,0x3e6addbaf60f9f,0x0,
  0x0,0x420d0b56a841a142,0x2ddbaf62ddb,0x0,0xd0a16a,0x0,0x0,0x65,
  0x0,0x42,0x0,0x42,0x3bebd9c76f2efdfa6bc7b3bf1dbcbbf3e9071c6ef6a5dfe791bf3,0x1ab07cdd7355ab57ac6ac5bb86cd56346cf9f366ab1a367cd1a,0x0,0x60c1ab1a3618306,
  0x0,0x6,0x2b57ad5ab57355ab56ad5eb57ad5ab57ac18d06ae6abd6355eb56ad5eb0634183573468357,0x5baf5ab57ad5ab5baf5ab1ab66addbaf6edd7346ab1ab66addbae68f9f3e68f9f,0x0,0x0,0x3d841a16a8405ec2,0x10b542841a142,
  0x0,0x0,0x0,0x42,0x57b772bd6af5eddcaf5cd56366eedbb86ee9a375cd56366eedbb86cd1b366cd1b,0x0,0xefdfa75d7af56bd777b6ce26ef77dbc97f7ee9ddf7efd3aebefab5ebbbdb671bddf6f2efdf5f7d5afb77,0x426eb9a3684d9b,
  0x0,0x43,0xbb5ec5dbb6ee5dbb76bdcb16eedbb976e9f40850a03e7d021,0x57346eb9aac6eb9a366cd1b366cd1b,0x0,0x16ee56ad76ddbad6eedb3f6ebd6b16eed8b75ebd6b07edd7ad62dddb76ebd83e6addbaf60f9f,0x0,0x56ad5cd57ac6abd6ad5ab57ad58d1a0c1ab56ae18d1a346ab56ae6831a,
  0x6abd6355eb56ad5eb06ae683573468357,0x0,0x0,0x6,0x0,0x42,0xba7ec20af6ee1b4374e214270ddd3e810a1386ee9f40850a1,0x0,
  0x7ae68dd73558dd7ad5eb87ae68d870c1eb9a361cd9b341eb9a366c39b,0x0,0x35ebad5f56be9d75f4ebaebf0adaf7d7ebaba6befd3ac1efd3ac1afc006bde17abce907bbc83ddebe0e5a19554a60eb,0xd7b2df2c3df177efcb7f5d7df576d95f5d8d9c6de3e57b6f2c3dfbe2efcf977dfd60f7e5abb46d95f5dbc3aec62d9c4a63bf7bbede4b79f765cf97766e7bf25ceb61bd7dede18673144929d1778b2a7f7e5b35f7b787177,0x2ddbb95ab56bb6eb56b76eedbb66ab5baf58fd8b774fd8b770d57ad76d9aad6ebd63f62ddd3e6addbaf60e1b3e6addbaf60f9f,0x176dd7ad62dddb76ebd6b75eb58b16eea1b75eb5baf5ac58b774f9ab76ebd83e6addbaf62ddb,0x0,0x176c086ac54f86342cf952a185db02545863e68fdb0c2ca9f,
  0x0,0x0,0x176bd8bb775ece3777f0afab8d8d7b2edde9d75f6d9c4f76dfc02f5d5c4574d7b0f1eefd3ac1ed1ad76a34babda7d1f3fef934eeedd7a68,0x5d346cdd6af5eedbb95cd1b366eb9a366cd9b,0x0,0x0,0x407eb9a3684d9b,0x0,
  0x1b366ab9a366c39b,0x0,0xad6eddbd5beedbdf72b6abb6edeadf6eedbe9af56cdf74a6cdf700ebd574adbe9ab795ba57a74d6f765129b059bd618e1fe818595e995ed1b75adcc,0x6febaf5eae15abebb772b74d7830ebefbfac1efbfac3d7875700d6ebd6d7aec5bb81ba43bd830c3ee55577adaf5e15d72d9bd75b5c3b07cde0bcb92f7d7aeb6badaec5e,0x58b75cd57ad72d9aad5eb58b770fd6ad5ec1f367eb56af60d1a,0x56ad5ebd6346ab57ad58d1aad5ab9a346ab56ae68d1a,0x20b75eb57ad62ddc3f5ab57b07eb56af62b56,0x0,
  0x0,0x0,0x1a346ab56ae68d1a,0x0,0x0,0x0,0x1b341eb9a366cd9b,0x0,
  0x0,0x1aeb57afab5ebd7af5ebaf5ab6baf5f56bd75ebead7af5c3875eb6bafab5ebd61e1c3,0x15eb57af5abdbb95eddcaf5ee56ad6ebd6af6ee57b86ad9bbb6ee5db770ddc356ee1ab66eedbb880fddba80fdd,0x21ebadae1d7ac1f56bd75b5eb0d58d1b850f5ae5f0e187850f5d6d61a1c3,0x1bad5eb56af58356346c306ac68d860c1ab1a3618306,0x0,0x0,0x15ec5dbb76bd8bb76ddcaf5aed8af62eddaf62edd436ee57bb62eddb772e56bb6ebd8436ee57bb62eddb772eddb96eedbb976edd,
  0x1a3468fd60c6831a,0x0,0x2e9f40850a1,0x0,0x6eb9a366cd9b,0x0,0x1b,0xb772bd6bb62bd8bb6ee57bb62e9ebb6ee1bb95ae9cb75ec21bb6ee05ba28f5d3e82e1a436cd9cba54b17bb72ddd,
  0xb772b56bb6edd6b76edd6b776ddd3f6ebd6b16eed8b772bd6ba7edd6b774fdbaf5ac5bba86ddbaf62c57b686ddbaf62ddb,0x430f0b5d6d61a1c3,0x540db0254a95,0x1ab1a3618306,0x0,0x6ab56ae68d1a,0x0,0x0,
  0x0,0x0,0x57af5eb57b772bdbb95ebd6af6ee57af5ab57bb6ee5db772bd6ad5eedbb972dddbb72ddd,0x0,0x0,0x7850f5d6d61a1c3,0x0,0x0,
  0x0,0x0,0x1f,0x6ad7aebd6af5b5d7ad5f56bd75abd7d7ab56bd5af5ebd5af5ead75ebd637aeb5735af56ad7ab5ebaf5abaf5daf56b87aebd6d7ab5ead66d7eb,0x1f3468fdb347ca9f,0x68fdb0c2ca9f,0x0,0x0,
  0xd5bcfdbe893038e8e3a24c07cd1fb6bb533de91c74b783a74,0x2b57af5abd6af5abd7af5abd70f5abd7af5abd7ad5ebd6375ab9a375abd7af5abd7ad5cdd7af5abd6ae6ebd7,0xd56eb60d5d3aeae9ab571b75b55bb95b960c187563e9d5e747b875712b72b6ad7aac5bb803929b3830bcc7920b8c3090dc0dab56b8560a9645654aac9aebea850ce1d,0x1b,0x16ee56ad5ab56b772b57ad5abd6b16ee58b772b57ad5abd6b16ee5cad5abd8b172b56af62b56,0x1,0x71b7af65dad6eedbe987562dfc4a713fd35ec436ebd6b16ee95dbd30bdc544f5de86ce5bb75c35816876e58712ddb3e6ce74,0xbb6ee5cad76dd7b16ee57bb62eddb772eddb96eedbb976edd,
  0x0,0x0,0x43,0x0,0x15eb56d75ebead7aebd7d5af5eb875eb6bafab5ebd61e1c3,0x0,0x0,0x0,
  0x1a,0x0,0x0,0x0,0x6fb7aab1a3faab6fb783a74b7ab7db,0x6aad5eb6ad55abd6d7ab56bd50b5d7ac6f5ead5af506aebe16b36be16b,0x1df5ece3776f2bddf1f7e7dfa75d7db6713ddf6f247ddbf3efd3ac3ed124f78b2a7f7e9d7b77,0x5db772bd6af5eedbb95eb57bb76bd6af76bd7,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2bd7ad5f5d6af5b5ead5af56bd75eb57d7ab5ead7aebd6d7ab5ead75f5eb,
  0x0,0x57ad5eb57ac6eb57af5eb57af5abd7af5abd6af5ebd7,0x0,0x0,0x0,0x1a3ebb533de91c74b783a74,0x0,0x0,
  0x0,0x6aaf58debd5ab5eaad5abafd5ab5c236bf56ad61a142,0xb772bddb176edbb976edbb976edd,0x0,0x0,0x0,0x0,0x0,
  0x6ad406b6a17580bd21a9ebd841b2ea8405ec2,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0xadaba6a,0x0,0x0,0x0,0x35ead75f5eb,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x18fd60c1a106,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x65,
  0x0,0x0,0x0,0x0,0x42,0x0,0x0]

set_option maxRecDepth 240000 in
def witnesses6 : List Nat := [
  0x22b28c9d28ca582e0c27605834a38aca3274a38aca32909d294a5294a32909d294a5,0x0,0x2232ec9d27605274bb2ee2388cbb8149d88cbb2ee232ecbb274bb2ec9d2ecbb274bb,0x0,0x20b8462f8be2f82e118be2f88e2982e058be1182e118be2f82e118be2f31ca32a4c72ecc1274c728ca931ca32a4c7,0xac2b2782527c2b0942b2942b0ac2b,0x0,0x28388e2990647ae6bfb3e83ae6bfb068382e2fb0a23a0e11b22298d6c390617b2647ae6bfb3d86ae6bfb0586ac60b8bec21e2cfa0e11b20968d6c33c217b250e9627661a599dd86ac41f2d478b3d870f49634cf016d0e82e83,
  0x0,0x0,0x25094252742509425094252742509425,0x0,0x2ec9d274bb88cbb2ec9d2ecbb2ecbb,0x0,0xaeab9aea7e90a4190a9c89223892baae6baaea7e6358ea71ab6b0bcaeaba725ca36952,0x0,
  0x82e0582e0b8160b82c250ac250ae0b8142b8160b0960582e0b0942b0ac250ac25,0x2b,0x82e0582e0b8160b82c2b8342b8360b8149d8160b28e0582e0b0ae0d81a0728c9d81a07,0x2238a62b82e0b8be2c88e05846328a60582e238a63282e0b8909d8162528cbb306322ecc182e2528cc784a24274a984e0b8909d8162528cbb3063228c9d274a328c9d28c9d274a3,0x19364c2b0958d64d9309593a142564d93,0x25094250942b2782509425,0x0,0x0,
  0x0,0x25,0x0,0x2b9a0e8394e89a26cba9ea7a3e8fab6adb2ecbb2eb3ae6b9a0d8794e53a25a5b2ecba9e1da3dc3ab63bb2eb3aceb99658794d4b696cbace1d70e3baceb994ecb,0x942509425,0x2ec9d2f0bb,0x28ca3274a3,0x0,
  0x88e298ae0b8ae0b8160b88e298ae0b82e068160581e0b88e298acbb3060d8ae0b81a058160782e238a62b28e062760728e0627607,0x0,0x0,0x193,0x18d64e8382e050ac9da0e0b094a39f683a0c250ae0b64d156351b63593a0c2b0ac9d64c2528d934558d46d8d64e83,0x193a0e0b8149da0e0b28e7da0e830ae0b4551b64e830ac9d64ca34551b64e83,0x22f31e0b8a4c1846232ee2f88cbb8a4c18bcc78bcbb304c731cc12ecbb304c7,0x2ec9d88cbb2f09d2ecbb,
  0x942b82e050ac9d82c2528ca382c250ae0b0ac250ae0b0ac9d094a30ac250ae0b,0xb2eb9ae6bfafe8361e0b82ea1a860500683a0e9ba6e0b07ebfafe7d5a6b9ae68361ecbb2eb95a6bf61d87b2ecbae56fafd7564e0b0aea121407a0d93a6c7f036bf3f56fae4f75d6cb61d6961ecba0d8d64e0b306832ecdf36587,0x2adab6cbb2e9b4cebf55d93b2ecbab6ad9f515b155d66689a260b28e83a0ecb88e2391e47a0d93844a99364da2599a9db71e6533adbd8d4cdb2ecba3d9fab5bd43ddbb2ddb4b6b3ab6cbb2e9bafecbab6ad9f6c5a268982e83a0ecbb2e2388e4791d938464d935996de538d6cbb2d9f6f5db,0x2a4a32ec9d88cbb2eca32a4bb,0x2ec9d88e2388e0b84623,0x2c5a6e9ba86a182c1fafe7d9f6a7a9e110f6b9a0e83a26898bcb58bcb5b2eb9ae6bfafe8361ec5b1689696a7874b5b16c5a6de7a85ed07ebfafe7d5bea77cc3dae6b9a0d75a257b2d4b5b2ecbae659afe7761ec5a55a5876c5b15ab6c6bfafd8d6deb9ae593666cb9c65f9966b,0x0,0x0,
  0x0,0x0,0x0,0xa2689a70438a4a309683a0e7e0962f2a443890bbaeab99f825a70432ee2f1fc7fae6b9aea5fa0d6f5be8979de71e68988e2428e83816062a623aea23274bb88eb9725ca635ab,0x2cba0e069fe8390e839fa298920581e83a0e068167fa0e85846112f225906358d64236ecb,0x0,0x64c2b2759328d1546d93a0c2b64d93,0x0,
  0x22f8bcbb304a33049d2ee293049d88cbb28e2f8be238a4c12ecc731cc12ecc7,0x0,0x22f8bcbb306298a49d31e2388ca32a4c78be2388e298a60b8be2f8462f8be2f2ecc131cc7304bb8be2f2ecc131cc7,0x0,0x0,0x0,0x0,0x2268be24896258a60689a2488e078222f8be2489626,
  0x2a4a32ecc788e23890a32a4bb,0x2b0ae0564c2582d939f58da0d8d64e83,0xae0564e0b9f68364e83,0x22f8be238a60b8a6058162382e2f8be238a4c12ee2f8bcc12ee2f,0x0,0x0,0x0,0xae050960b0ac9d28e0b,
  0x0,0x64c2b0959363683635930ad93,0x0,0x0,0x28ca32760b274a328ca3,0x0,0x94256358d6358d9f4256358d,0x2ba5458d91e479f98da9cc71fe298a6060967d9fa7da0e839f98d846118907f8a48501ead334f785e17908f791cfd5be539665f61eb991e834562f8a60b2767d9f67e6368364d8d844a910cc18d6172bc6137d51,
  0x844c18160581a0b84605,0x22faea2382e1188e23890bb81ca3276082a4bb31e8fae6baa0e89,0x0,0x0,0x0,0x0,0x193,0x0,
  0x0,0x0,0x0,0x0,0x0,0x958d63593,0xb2ecbaeab9aeebfa0ebcb1689a9ebdb2e8fab6cb,0x0,
  0x22f2f2142f63230cbe310ca31cac328c72b0ca,0x0,0x2b0b02d2789f2942b0b02d0b42c0ac2d0b02b,0x0,0x88e2481a0681606892248160688e24892248189d8909e2ecbc2f0bb2f09e2749e2f20627624278bb2f0bc278bc278bc,0x2328920b8321184a328920682e248321184a2f2f20682e248321184a2f278bc278bc,0x0,0x0,
  0x0,0x0,0x250960c2749d0949e81605814250949e0949e2782509826278252789e09426,0x0,0x958d6398d,0x2a4bd2909d8149d2789f2a49d,0x250949d278252749e0942582c9e094250942509425,0x2ee112ecbc28c9e28c9d82ca327a242ec9e2ee112ecbc894a32f0bb2eca32f0bb,
  0x0,0x0,0x9e28ca382ca32789d2789e28ca328ca3,0x0,0xbb844a92f0c12760b28c9e31cbc88e23892232760b82c9e2ee11844bc31cbb88cbb2f0a32a4a928cbb88cbb2f0a32a4bb,0x0,0x942b0ac250949d2782b09425,0x250949d,
  0x82e0582e0b28e0b82c9e27c9e27e05814a382e0b274a382e0b2789f2789f28c9d2789f,0x0,0xac250ac2b,0xae6bf9fa7d9f6a7a72238162389205ab6ba9064190a7db2eb9afebfae968afeb9afebf9f96990a7da9ea7a70798920588e24006adab6ba3c64190969b2e59afd875a2bf97ebf61d6f9096fa9c791fe2401c7f006ad3c4f73dd6996587ae5939f4a9814af,0x0,0x29b9368aa6e29a2ea18ac019f647a127d8be8ca9e2c1e63088eb9a1683a1a898c8b588e8ca9e301e6b9a3ebaae683aee47a1001a26bc9368a1e4b5a30b51e29baf24da28433068b124259f6bb91e84094c7a304f10e302eebaae6850ae860c4ac2ee8c2d47fae68fa3eba97d93aec1f5bd99af03d79d9c846bc846248960baee0b81a2688eba88ca32a62fae68f725caaeebc,0x274a30949d278a32749d,0x0,
  0x0,0x0,0xae0b82e052760582ca38160b82c2b82e0582c2b0ac2b28c9d8160b0ac2b,0x0,0x8bcbb8a629816052762f8be248909d2ee058a624276058149d8bcbb8a629892293049d2749d31e2931cc1274c7276293049d2749d31e29304c1,0xac2564d93,0x250ac2b,0x0,
  0x2a62684624894a38960b81a262ee2488ca32a4bb8bcc72ee2388e2488ca38960b818a989a118921431cbb88e2389225898a928cbb31cbb88e2389225898bb,0x82e058142b8160b82c258160b82e0b0942b0ac250942b0ac250ac250942b,0x82e05816068160b82e078160b82e0b0ae0d81a070ae0d28e062760781a070ae0d,0x22f2ee298a60627a0b81a05816058162f88e298a60682e298189d814c78a4c78a60b8a6062760531e29304c1,0x0,0x0,0x0,0x0,
  0x19364d8d82c9d0ac250949da0d1563515636839f42b0ad9364d930ad9364d93,0x0,0xaca382c9d28c25274250960b8142b28c2b28ca30aca3,0xa989a11892252909d8a4c181a0581606814a381e0b830a989a11892133049d8160581a0789a113049d8160581a0789a05,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x28c250951b6358da0e7d0ad8d64c2563593,0x0,0x0,0x0,0x0,0xad9364e83,0x0,0xa30ae0b,
  0x0,0x0,0xad936358d635930958d,0x0,0xac250ac2b,0x0,0x0,0x982609426,
  0x2682e0c2749e2749e81a05818262749e2749e2789d2789e2789d2789d2789e2749e0989e,0x2112f09d84e0b27a0c274bc8c8bb84a24816242f2248309d844bc2f23282e122f224274bc2f09e2ee322ec9d278bc2f224274bc2f09e2ee322f0bc,0x0,0x0,0x0,0x18e6358e,0x25094260949d278250949d27825098250960b2782509425094250942509425,0x0,
  0x949d0949d2789d0989e0960b27825274252749d0949d,0x0,0x94250949d,0x2238a62a816058a62a8160588e2a81605816238a62a816298189d2762f2ee138a62a8bcbb84e298309d84e298aa06274bb8aa298189d2762f2ee138a62a8a4c1278c784cc78961327a293049e31e13304c1,0x2238a606816058be2488e0588e2488e23816238be2488e242ee292762f2ee2f8be248bcbb8a62981a292762f8be24274bb892242ee292762f2ee2f8be242f0c131e2f31cc1304c72f0c131e2f,0x9d0949d,0x892298aa058aa0581605892298aa0582e068149d8be2484e298aa2f892138a60c8aa0b81a052762f892138a62a82e29818c784cc78960b8a60631e13304c1,0x0,
  0x0,0x2582e0c8160528c9e816050949e816058142582e0c82e060960c82c2b28c2b81c9e28ca327a0b818258320b0aca30aca3,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x94a3098256351b6398d636839f8250ad8d635930958d63593,0x0,0x0,0x0,0x88e058aa05816238c22388e0588e238c2232ee0c276122ecbb8c2122ec9d8320c274bb848bb8309d848bb2ee30278bc2f09e278bc,0x0,0x2242ee2982c9e276298a49e816062749d890bb8a62981a052749e2f0a32f0a328e052749e2f0a32749d,
  0x0,0xaea3994e5454a7eb358d63a428ce358d8daa72ce6adac892328be302f2baae6baaea7ea1683a118ea7286a268a6b0bc8c87f202bab3dc972abaa1e8fa41ca36a333dcf854a3997e60b3eba8e6b9aea7e90a3390642a72248ca23892baaeab9aeaba9fa856358ea72866adac8cabaaea87725ca8ce39,0x892ce846128c606b360b832328922488e248920d8360b8320e83a1184a32aeacfae6bab36ce,0x266398e,0x2f09e2f0bc890bb2f09e2f0bc,0x2cfaeabaae6baaea7ea1683a129ca1a89a2a32aea87a3e908ce39,0xb42c0ac2b0b02d,0x0,
  0xa168581a078367e9fe856559582e0ca0e0da1285,0x20b84a138ca248962c8ca3284a1382e0b8ca128162c84e24896328b0bc8c8bd310ca2a8ab28cca274c42f0bd310ca,0x94260b49d27a060b60b83206094260b426094250982d0b426094250982d,0x2d82e0c818250982d09825094260b426094250982d,0x0,0x0,0x9e0949e0949e27825094258302609826,0x0,
  0x989d2789d2749d2789e0949d0989d0949d,0xbb2749e2f224274bc2f09e2ecbc2f0bc,0x0,0x0,0x22f31cbc2f60728ca48189d2962f31cbc2f49f278c731c9f278c7,0x0,0x846058160b88e2388e2388e2382e1188e232ee0b28e112a623844a98160b28e232ee232ee0b28e112a62328ca92a4a328ca9,0x942509425,
  0xac2b094a32789f0ac2b,0x0,0x0,0x9425a127d8142527a058160527a7d9f605094258318d4598d6358da118e63825818268318d9f98d09425a10266398e,0x0,0x9d0949d,0x9d8149d8149d816052760527605276058149d814252749d2749d8149d8149d0949d,0x64c2b635930959309593,
  0x94250942b09425,0x8be2388e298a60b8a49d8a6298162328e2388e0b82ca388e2928e2f88e238a62982ca38bcbb3062f8be238a62f8bcbb304c1304bb2eca38bcbb3062f8be238a4c731cc731cc7,0x0,0x0,0x0,0x205814a382e0b274a382e0b2789f2789f28c9d2789f,0x0,0x20b81a0728ca328c9d2749d82e06816078160b28c9d28c2b0942b0aca328c9d28ca3,
  0x956bfb31699f641a168384686a263207e0588e0d82e7d9f683a127d8be238468a88e138a63000617a1e8f8cd878d64185e909061991e365a6cb9661b94e54966559dd6895557aea7daea41a15932a6866ac858169c88e0d0ae839f67daea7d9fe83a116f8bc4382211a287f84c97004afa1dc93f6351860985e903de1943d69ace1b52e599debf9f6ba9051ba2605a722328e839f67d9f6ba5be7f64d8d31e080c5ac1268f336090ddca19c73,0x0,0x20c276050949e81605814250960c0949e094250960c098252782527825094258302609826,0x0,0x28e052760b8160b0ac2b82c2b0ac2b,0xa3304c1274bb2ee293049d88cbb28e2f2ecc18be2f89225304bb31cc7304bb31cc7,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x2293049e88cbb27e2f2ecc18be2f89225304bb31e2f304bb31e2f,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x958d6358d,0x0,0x0,
  0x22a2762927a3128ca482e0c2789e8a89d8a49e8c6298aa0d28ca4290a3294a428ca5834a3290a428ca5294a5,0x0,0xa32763228c9e27ca381ca32909d8189d294a32763228cbc2f49f278a328c9f278a3,0x0,0x2238462488c9d8960b8320b2789d896292920c2762482c9e88e1189223276258a60c292232f0a32ee11844bc894bb844bb2f09f28c9f292232f0a32ee11844bc894bb2ecbb2ecbb,0x0,0x262749e294a428ca5098a32909d2909e28c262749e2942d098250989e2949e2749e,0x2789d2749e2789d2789e2742682e0c2789e2789e2789e,
  0x308c13249e8c4c130a122ecc2844bc304bc838a92a8c9324aa2a4a6324aa2a4a6,0x0,0x0,0x0,0x0,0x0,0xaeaba8be308d63694e54aeaba8360e8be85a1a3083e35a1e3694e5497a5e8360e2d285a18ba83cd2a1cd8529500a830649980d99e,0x8c8c73209e308bc304c831cca328ca,
  0x0,0xb02b294a3290262902528c2c0aca50b4a5,0x0,0x2122ee112f23182e0c8309d82c9e8ca1184a068309d8920b27a122ee112f2328be30278a42f0a32a8a931cbc2eca52789d2989e290bc28caa2a4c7,0x23231cc881a0c2762482c9e848bb844bc8ca2f8c09e290bc28caa2a6323289e290bc28caa2a632,0x0,0x0,0x0,
  0x0,0xc12ee2631caa2acc382c9e8160b8189d27e0728ca5304bb898c72a8ab28c9d82ca32789f2f8be28c9d82ca32789f2f8a3,0x0,0x328c42f4bc8c8a32a8ab328ca,0xac270982b094a32789f0ac2b,0xaea85a76c19fa7e82ea1a8a0581685a6ea382e84afec09fabaaee84aea4d952baa16cda76c15baba93654aea85b369db056ea767e82e4fa86a2002c1816baa164ea6ea307a84b36bfb016e94ebaaed8caeacf936545b992b341e632bab3e4d95170656cd03576a758e0ae4f21420b0425ae9959387f21d94b35873fa533e0f9982cf1e4f2ad67eb3e059fa8582e13a127e2f237366cf,0x251a2a4ab2e4ea7291956bbb0586b3e8390e47aba7dac2ceaf2c26aa2488ea982e068927f90e85a0e8c84a86a024aa2a32b229da907eb3eb1916c973a8d8b687a7ec3aea1994691aacfc95e4c8e2cfa4eb0482cab3d44b2a51a2a4ab3ecb93934a465554d59b3e8390e5191eae456b0b395456a2492a23aa4a390e0689283a2a249fe9190e8564e8c2aa86ac2809299a32ac86b5b4b3eb137561a34c5a1ecfa7ec3728b1945a16ecef342cf68dc077e5192acfb2e4e956cf90e5191eaeb3a2492a23aa64381a24b3e83a2a249fe9190e85a3286ac28092ac8ac68da1ecfa7ec3946cf,0xc72f20e2a4aa2acc22760728ca4328bc848bb30a0b27a24816248909d81e0b830c72f20e846128c8aa28cbc8909d2f09f298a627caa28cbc8909d2f09f298bc,
  0x328bc848bb30a0b27a2481624890a381e0b830c72aa0e846128c8aa28cbc8920589207838aa28cbc892058920783a24,0x0,0x0,0x0,0x28c2b094a32789f28ca3,0x18e82e849fa052749e8167e8149e9fa7e9f82582e0c455164558ea0e8463a85636058182509a0c9f67ea0d8e82e8428d8e4702563a85,0x2238461288ca384e2983229274a384e298320c2762328e1288e2b816298309d88e29276238461288ca384e298ac9d894c1292112ecc12ee268462484cbb89a118922530613290bb2f09d894c1292112ecc12ee268462484cbd2a6262a4bd2a626,0x64c2763993095930998f09593,
  0x0,0x982b094250982709425,0x2760b8189d814a327a058149d27a05276052760b81a0b8189d82e060aca328ca382e0628c9e2749e82e062760b818a328ca30aca328ca328ca3,0x0,0x27a0b83205814a3292058149d2909d8160527a0b8302c82c9e82e0c0ac9f0ae0728e0b8309f2760c2920b27a0b8302b27c2b81c9f0ae07,0x2238461288e0784e298309d8ae0582e0c8160681e0688e1184a2381e138a62b276078a60c81624894bb89a11892132ee26846248949d81e2983205892252ee268462484cbd2ee26844bd2ee26,0x0,0x0,
  0x22a27629276138a60c8309d2749d8aa298309d816292762a27629276138a62a894c12909d304a430613290c12f4a4894c12909d304a4306132f4bd,0x81a0b81a0527a059f6052760b81a0b81a0682e060ae0b28e0b27a0b81a0682e0628e0b82c2b82e0b28e0b,0x0,0x0,0x0,0x83206814a327a0581a050960b8320b27a0b0960b830a328ca3278a382c9e82c2582e0c28c2528ca3094a3,0x21288e2a8a60628e138a62a81629832058922981a238461288e0b84e298a89d894c183211890c12ee088461284caa30613276253060c84624304bb8221184a132f4a9820bd2a608,0x0,
  0x9d30a29832058162981a3088e2f27a138a62a894c12909d304c231e13894c12909d304c231e132f4bd,0x0,0x0,0x9e28e0b818a3278258320b818258320b0960b8302b81ca30ae0728ca30ae07,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x193636839fa7f82e83,
  0x0,0x0,0xb2e83a26a7a3eadb2ecfb2e35b068394ec2a26a7a3ec9ab6cfb2ecfacaab8d6c161ab194ec26921c70ac98eacfacacaaacd364ab152d986f1da58567,0x20588e2388e2382e118c2238462a8160b8c22388e3088e0b846232ee2b28e2c2a6308b0a98aa2b28e302ee3028ca930cc4310c3,0x231304c28c0bb30e2f2f0bd8c8c7320c9324c831cca324c831cca,0x0,0xa3290a528ca4274a52789f28ca42942d0b02b0b4a5294a428ca5,0x0,
  0x9e84612892318a62a8309d82c9e8c6298aa238309d8920b2789e84612892318a62a890bb292232f0a383a1184a31838a92a8c9290a3326242eca488cbc28e0e846128c4bc2eca6298bc2eca6,0x231304c288e0d82e2481e0c27a1184a248c6298aa242eca488cbc28e0e846128c4c9890bb292232f0a383a1184a312f0bb838bc2ee0e,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x9d28e0c276052749e276058149d28c9e2789d28e0c0989e2789d2789e274a38309e0989e,0x0,0x2242ee052749e8189d88cbb2f2232ee06276242ee2388e242ec9e2f0bb2f09d278bb2ec9e2f0bb,0x0,0x298a58189d278a52989e,0x9e2749d2789d2749e2749d2789e2749d0989d2749d2789d,
  0x890bb2f0a5296062749e2f2242ecbc8349e2f0bc278bc,0x0,0x0,0x0,0x0,0xb426094250982d,0x0,0x8be0b82e298461188e2f8be238a62f8be232ee293062f31e2f8bcc782e293061188cbb8bcbb304c72ecc131cc7304bb,
  0x2749f2789d,0x2232ecbc2749d2749e88cbc276232ecbc274bb2ecbb2ecbb,0x0,0x9e2789e2749e,0x2749d0989d,0x278bc2ecbc,0x82e0582e0b0ae0b0942b2789f8142b82c250ae0b0942b0ac25,0x2f4bc31cc7,
  0xa327c9e28ca3,0x9e844bb2f09f278a3306242eca4276232eca327a11844bc81cbc2eca92ecbc2eca9,0xbd890bb2909d88cbb28c9e84611892252f0bb844bc2ee11,0x0,0x0,0x29ba862b82e7da9e2c84683a26328be2fae6bfa1683b1686a268ca9e322d2c5a2a9ba2ea18ac1eafe849f68ca9e2c0f2b9a1683a1a898c8b42d6cbaeab9aeebfa1586af2c5a19a4a321c2d2bcb168a7868b7fc1eaeebfa1169a321d0f2baae68561e86694b4b2ecbaea59aee7761abca55a4872bc755344d6bb73d164daba72517462cb9c5ca72dcc,0x274a3832050949e096052789d8149d28e0c09425830260982581a0c274a38302609826,0x2eca38149d2789f2ec9d,
  0x29baeabaa160ba117082e7e81e0b83007a1205aea7ea729b83007a1683a1170ae6baa0d70aea9baea60a14005babaa6eba5c2850958e82d8e81c0702284096ba63a9c1fc26a156f5c2b93e18dae9e79816eaea059fa859f49d81a7e2f11636660,0xafe248e24d9393495683832c68161991e48456ce8468a8928a88e2a2768381a05892249fe83830258bcbca1a11a28448c8a32aaba951519223536a8785e9072a1937d1c93638484e6b3e238e29ba727f81a199f67ea1a24a2a238328381a24816248927fa0e0c846868468a8b29085e8785e9086638,0x2f09d2f09d8909d2f0a32a8bc,0x2f09d892058920783a24,0x8462488e258a60c81ca3896298189d89223832292762381ca38462488e258a60c306232eca38461189225846118922528cc12f0c188cbb28e1184624894bb2a4a92eca9,0x22f84a2384e2983629832058522f83a238360b83a11850c788e298360b8be0e846148be328be2488e258a60d89a2f83a1489a2f892258962981a268922381e088be2488e258a60d89a2f83a148be2f89225898c7304bb8be2f89225898c7,0x6568582c26a127e0942609d8d6358e654266342563995,0x0,
  0x0,0x638a363605818250989e9f67e636830960b9f82628d8d6398d0958d638a3,0x88e238920728ca3278bb2f20b28c9e88cbb28e2388e2481ca32ecbb2eca32ecbb,0x2118922389629830a48a49d8160782e118922389629830c18162381e11846248961184624894c18162381e1184624894bb846112ee11,0x0,0x0,0x205818a382e0628c9d8149d2760b8189d8160b8189d274a328e05818a32749d28c9d28e05818a32749d,0x82e0681ca382e0c27c9d8160d278a58160b8160b834a32789f28e0b81a0728ca327c9e28e0b81a0728ca3,
  0x0,0x20c814a32789d8149d28e0c274a38302528c9e274a38302509425,0x25818268318d9f98d09425a10266398e,0x22388e2481e0b82e068162428e2388e2481ca32ee2388ca32ee23,0x0,0x0,0x0,0x20581a0b27a0b81a7d8160b81a0581a0b82e0581a0b8160582e0581a0b81605,
  0x205276058149d8149d2749d,0x0,0x0,0x0,0x0,0x0,0x0,0x2a49e2f4a38149d2789f2a49d,
  0x28ca3278a382c9e0960b0960b8182628c25098a328c25098a3,0xbc28e0b8160b81a23890a388e238920728cbb88ca32ee23,0x0,0x0,0x0,0x28c9d28c9d28e0b81a0728ca3,0x2f4a38160581a0782205,0x0,
  0x0,0x206892248920b8321184a248461281a0b832248920b8321184a2481a0b8920c846128461282e0c81a0b8920c84612278bc278bc,0x290a3294a32909d278a3290a428ca52942c0aca5294a428ca5,0x0,0x81624892ba9f69ca86a889224a86a281605a9ea8892ba892adb32baaeac09f6c5a72c8a86a81faa18924fa86a2002a8816c8a9ea81faba1facfab6cc1fabab0000b147eb20962eaa12024f07c98aa007b20b50f880b3d8769a600903c31a2f2ae2a32acf,0x294a52789d0989d278a52789e,0x0,0x0,
  0x0,0x0,0x0,0x2942c0aca5,0x2838160b82e7da0e8364e8564e8582e7d83283a0e0d8160b0ae84a15936559583685,0x0,0x2248a62a816058be3089205892308162481629892298c0bc8922a2762f2f2328a6308bcbc84e298aa2a276328be308c09d2f2308a4bc276298c8c1320bc308c78c8c784cc28c8c8304ca,0xb02b2942c0aca32902d098a4094a30942682e0c0b02b2942c0ac2d0b42c0aca5,
  0x294262902528c25098a32902c0aca50b02b2942c0aca5,0x0,0x0,0x8461184a23306138a62a82e0b8320531e148be302ee238320584a238c22f2ee2382e0b832058461184a2331e148be3031e2388e2488ca381e0b830a98221184a142a6088461284ca381e0b83214892238321231e2388e2488ca381e0b830a98221184a142ee2388e2481e082809f2f0bb88e2389207820bb,0x8461184a23896138a62a832058aa292760581e0b832058461184a23896138a62a30605816068160781e0b830a98221184a132a6088461284ca430605816068160781e0b830a98221184a13276058160681e088209d8160581a0782205,0x0,0x18e8167ea142b0960b830276518e8160c0998ea0e849fa839f98e82e840949d2789f6558d639154591d6398e09c266558d63a059fa850958e,0x0,
  0x0,0x0,0x636058182509a0c9f67ea0d8e82e8481d8ea142563a85,0x0,0x2c0ac9f0b026290a32902528c2509a0b8302c0ac9f09c2c0ac2709c2c0ac9f,0x0,0x82e0628c9e2760682e062760b8189d28ca328e0b28ca32760b,0x28e0b8309f2760c2920b27a0b830a381c2b81c9f28e07,
  0x0,0x0,0x9e28c2528ca427c2582e0c81a0b8142582e0c0949d2789f09c250949d2789f0949f09c250949d2789f09425,0x0,0x0,0x0,0xa32902528c25098a32902c0ac9f09c2c0ac9f09c2c0ac9f,0x0,
  0x0,0x27a0b81a0682e062760b82ca382e0b2760b,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x20588e2388e2382e118c2238462a8160b8c22388e2382e118c2232ee0d82e0e8463083a118aa0d82e302ee0d82e0e846308360e8b22b8360e,0x0,0x294a428ca3290a5294a5,0x81605816058149d8149d8309d8309d8160c81605832058149d8309d8302c2920c8320c2742c,
  0x2749e2942c0aca32902d274a52789f09a0682e0c2749e29426094250982d098260b4260949d278a509826,0xa5274a4278a30989e28ca42749e294260949d278a5098260949d278a509826,0x0,0x0,0x0,0x2238a62b82e0c8a62a8160d88e2b82e0b88e2982e2b28e24894a58be1288e138a62b8be1288e138a62b894a484e298aa242961288e2b28e2f88e2930e2f2f0bd89a2f84a1389a2f84a132f6132f2128bcc789a26,0x0,0x27d88e069067eae6bfb027db027d9faa78c22381a23a8606ab63690641afe7eb32b9956bfb0168b0168afe7ea32a78c078a860688ea101a8dab6363c241afd6eb3258955865b988afd70a303d01aa10207925e8d16d6e3c50f97986a0c8b82c91,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2248962b8360689a2c83a07822328520d83a148c8ca892258ae0d89a2c83a32852328be30892318962b8a62a81a3289a2c88e2b81e2c82232892258362683a148be30892318962b8ca268b2328ca2f8c2318c6298aa328c2238ae2c8be24896268ca2f8c2318ca328c6308be32,
  0x0,0x0,0x2238162a8160588e3088e238162388e238162388e3088e238c0bb8a89d8c0bb2ee308c0bb2762a8a89d2ee302ec9d2ee238c0bb8a89d8c0bb2ee302ecc8308c8320c22ecc8308c8,0x2789d2789e274a38309d2789d,0x0,0x0,0x0,0x278a3278a3278a328c9e2760b2789e28c2628ca3278a3,
  0x0,0xa488c9d2789f28e06274a5292232749e27c9e2749d2789d,0x0,0x846058160b88e2388e2388e0b8462388e2388e0b82e1184623846118160b82e232ee2388e0b82e118462388e0b8461182e2382e11,0x20e2ecbc27a0d2749e2f223892248360b8320e846128ca242ecbc278bc2f09e890bb2f09e2f0bc,0x0,0x2789e2789d2789e2789e,0x2749d2789d,
  0x2749f2909d2789f2749d,0x2f2082a4bc2f60728ca42f4bb8189d816068160782e0c2f2088461284c9e8149d2789f2a4a927c9e8149d2789f2a49d,0x2acbb8189d816068160782e0c2aa088461284c9e8160581a078209e8160581a0782205,0x0,0x0,0x0,0x0,0xa328ca3,
  0x0,0x2789e2749e,0x9e27606,0x0,0x29ba860d82e0d82e0582e9ba860bafe7e9f6b99fe83b169ca6e9da860d07ac5a729ba76a18341f8341fa8605a6e0bb169ba841fafebf9f969ae6b99fd87b16c5a71e1a75ff07ac5b169c1fe9d2141f07ea101e9b036c51fc85afd0f5a6b93c587b1695785ffb14c71fc858a62331dcf72695,0x8be2488e258a60d834a3896298320c2762488e0d8a49d88ca38be238a625304a4890bb2962f8be248962f8be24894a5894a4890c12ee2f2f4bc8be2f,0x9427098250b09d2789f09425,0x98250b09d2789f09425,
  0x8be1288e138a62b8a60c816148be2c88e0d82e0e8463231e238a60b8be118bcca8be2488e258a60d89a2f83a1489a2f84a138962983214892238360e8be238a62f8be2f8922589a26896248be2f,0x2628e0b818a32782b2760b8182628c2628ca3098a3,0x208846248960782e0689a2488e0c848c788e2488e0782e0c8221184a1488e2389207820a928cbc88e2389207820bb,0x0,0x0,0x20b81a0782e0628e0581c9d8160b834a3274a382e0681ca328ca32760b81a0728ca3,0x2581a0c274a38302609826,0x0,
  0x8221189225290c1816068160782e0c8221184a138160581a07822118160581a0782205,0x0,0x0,0x638250998e636059fa850958e,0x0,0x0,0x0,0x0,
  0x0,0x28c9e28c2b2760b8182528c2528ca3094a3,0x0,0x958d63a0b,0x28c9d28e0581a0b2749d,0x27c9e28e0b81a0728ca3,0x0,0x0,
  0x28c250949d278a309425,0x82e0581a0b81605,0xa6e07a86a38167d822a7a92238c284a2a8c8c2aa88eb99fe479267da024d92a9b85250a9eaa1e29b9364ea6e0793ea1a8c009f6479227d82250a9ea41e230aea43a1244a2a8c1e2aa1e2b9a3e90ae67fa464792568a02929364a780b49421c2ea9ba4a4d939e727e4f7b4989f69191e485bca0941f32d8bba3eba90c0891080671baae6bda3e9096575a450f6317ba492d6a9b6a6e9293522a2e7da46474728ca3eba90e44ae6bd605ca685a2,0x252749e27ca4274a32909f28c9d2920528e0b830252749e27c9e0949d2789f2749d27c9e0949d2789f2749d,0x0,0x0,0x2949e274a5,0x2248a62a816058be308922489224816248a63089205892248920c81611892328a6308462484e298aa0c816328be302f205892248920c81611892328a6308920b848bc832118ca2f84e2a8ca2482e122f20c846328b22c,
  0xb02b294a3290a52749e82e0c0b02b2942c0aca52942c0aca5,0x2949d278a329026094a50982529426094a5,0x0,0x0,0x20e84612890c98c6258ae0d82e0c818ca8ca268b2302ee238ae0b8b2118ca2f2f2248960c89a12850ca8c8c73222488e24890a58c6258aca68ca268b23229a32846128c4a58c60b832323222488e2b8b0c788e2489626328bc8ca23892318ca328c62488e32,0x20681e0d8367e9fe85a159582e0c81a8383607a12858367e9fe85a142d65595,0x0,0x0,
  0x0,0xb42c0aca5,0x9e82e0c8160b832050960c0960582c2c0960b8302b81c2b81e0b8309f0960c82c2b81e07,0x960581a070960b8309f8160c2782b814a382e0c0949d2789f0960581a072749d27c9e0960581a072749d,0x0,0x63a059fa852911b9fa8582e840960581a0763a7d9fa859fa7e63a059fa858167e,0x0,0x0,
  0x0,0x654260b18d64c2563a0ba102c0ac2765193655940ad95,0x0,0x278a328ca427c2b814a382e0c0949d2789f0949d2789f2749f0949d2789f2749d,0x0,0x9c266558d63a059fa850958e,0x0,0x0,
  0xaca3290276351b0942682e840b02b09d9464d8f09d940ad8f,0x0,0x0,0x0,0x0,0x9c2c0ac9f,0x0,0x0,
  0x9fa0682e7da12baa86c09fabaa86c09faa181a0da6ea382ec09f6baaee8493654aeacda86c05ba4d952bab36a1b016ea8406a720d93a9ba8c00b016894ebaaed6e8e64d9525eb341e6323993654982cd0798c25e9c0b64e1e424442533c9868e5e0979928e5e798189549ac7265e,0x0,0x2238a62a8160c8a62a8162381605832238a62a8162a2762481e0c8461288e138a62a8461288e138a62a81e0c84e298aa238a89d892078321184a2384e298a8c288e2481e088461284e088461284e2584cc288e2481e088461284e118220884608,0x0,0xb4260949d278a509826,0x0,0x0,0x20b832a1a8a06a0e0da6ea381e84a169ca760dafec09fab9b067faeabba16cbb32bab36bbb0592a8e0ba760cb1ea1a8806b0683a720db1a9ba8c0caee84aea85b169ca742ab36bfb016eb32b9b0574b2ebaaed92b3ecbb316eb357464aa30ae9d0b2c721486b0593a702db187f21ebb652ba656c520081b34fd3facc3dcffb2cf83e6cfaceb4ad60d81e31a16068c27f9fa2f8de368d5db,
  0x27e9fe8582e0c82e0ca0e0d8160da128581a07a0e849f6859fa7fa0e84a1683a12858360729685818a49fe7e28d1d4711b65685,0x0,0x0,0x2a1aa224a0e0ea26328a607a128a84e308929ba8e0b9faba91e489f69e84a4d93a9cb22a1aa07eb22a1aa07e9f641a168383a86a263207a9c81eba9fe84a028a84c428924ea6ea307a479fa17a42ba8664792000a78428e24d9387eb20962eac8124509f6ba906850aca6a18431329c27e41aea7f09a800c8452024e79ca291d70a1e17a4260865870908a8e03c698c68ca06ae89d294a688e412f09f2812246e873de605c578,0x6558e274a50991645d8e9fa0ba1025098276358d639956382663425639950958e,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x2838160b82e7da0e7da0e85a0e8582e058320b9f683a0e0b836859f684656858360ca1683a14a547285,0x0,
  0x81a0b8309e81a0b83205816058320681a0682e0b8302681a0b8320581a0d816068360b830a5832058309e82e0682c9d8360581a0d27a068360681606,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x20681e0d81a0b832078160d8360681e0681e0d82e0c8360b8320d82e0c29605834a481a0728e0b8320d2960d8360c82e0d,0x88e0b8aa0582e058160b88e0b8aa058160c8160d8163088e0b8aa3088e0b8a89d8160c8160d8163088e0b8a89d8aa2b320c82762a8acc8,0x0,0x890bb8a60b81a062762f8462488cbb274bb8be23890bb8189d890bb8be2f892232ecbc278bc8bcbc82c9e844bb88cbb2f09e2f22f2ecbb,0x28388e2990647b2e83a0ecba0e0b88e23a0e298a6419064791ecbb2e8361acb61e0b82e231e683a0e2925e413c64743ecb9658661e0b07c79a0d8725cf143e590ad93,
  0x22b89a32892258b2328ca2b89a248962c8ca3283a24852258b23283a24852258b232310ca310ca,0x289a729b8962983007a0e7e9f6268be121fe24aea839fa89a722f1e6301feb9aeab99fe83a1169a0289a29e1850781fa89a269c79e2501c08a0e839f96f8987f200bbae6baa0c08a24801e480ae6b9aea5f9fd695c280785e81e2894cd3482e8345516846b9ae91b486b9725ca46d21,0x274a32789d278a32749d,0xa3274a3,0x0,0x2a8a488cbb2f09f280bb,0xa6e2983205a0ea181605a6e0d82ebfa127dae685a0e4da729ba76a183000a269ca6e258a60c00683a840183205a729b8341faeebfa1169aeab9a15699364da7078a741e01a89a269c1fe2507c080948583025a707f07ebb61d70ae8f75a64d1e47e07a8910c4427c9e1119372879,0x8c2239368aa6e8ba862a0062a81647a127da32a78c079a260ba0eb991e838464da26a71e686a262b07e85a0ecbaeab990e47a15878b03d9124da19a5a321d1e2302ee449368a10e8b124a48a89d90e47a1025a304f2aa8928e83b2eb991c252a64d10c4fa199909e8564ecbb2eba97e433f5950a24440d968762391211892258164382e0689a23816cb88e0b84689a0ecbb2e2436cdc,
  0x0,0xa5834a3290a5294a5,0x0,0x84612892318a62a0220b832068ca2f8c080892ba9fa9c202328be30202b9aeabaa1683a1006a1a89a287e8c8b42ea0e8461211231304c28360b830268c8c7320bcae826112321fc80aeab9ae880a141f082860f43e23a0e2a4aa3260d28ca432a248caba1fc80294a6,0x2f0a58189d278a52f09e,0x9e2789d2789e2789e,0x81a0581a0d83a06,0x8462488e258a60c8360b896298309d88e0b81a0588e0d82e1189223896298320b82e0689223836118462489611846248960d8960b82e0689223836118462489625892118462589211,
  0x2749f0b09d2789f2749d,0x989d2789f2749d,0x21184a2384e298aa0b832058522f8c223816238c0bb88e0b832058461288e148be30322238922381e0b8320884612852088461284e0782e0c85223322238922381e0b83208846128522388e2481e088220788e238920782223,0x0,0x0,0x0,0x0,0x2268be122761328ca58a49ea1683a102584cc12922327e849f6850ae122eca58bc2609e85a0e8463a8563d958988b2008189a0b81a0782e8582e0c84e05a12058361282e8582d1c47626,
  0x20e846128c60d82e0c8c8c8892238321231e238920b844ca892238920d83a0e8362488e24,0x8be2488e258a60d8360b8160582e2f88e2982e0c816058360b8be2488e258a60d81e0b832068160d8be2f892258be2f892258a6238be0782e0c81a058362f8be24896258922f8be258922f,0x0,0x0,0x0,0x8142b82c250ae0b28e0b2789f2789f0ac252789f,0x0,0x20b81a0782e0c27e058349e8160b28e0b81a0728e0b81e0682e0b,
  0x28aa6e2a01e83a127d8522f8c07f8a6069fa839fa1189229006258a60c0064190a419fe83a1169a0289a287884c1e01a8a10ca49fe83a1025850c72022927a7d9fa8309611110498940102241906425be7f61d70a00791e81e8927f28c2631e0b9f49e28ca982e415bd7064c43,0xaf2c5a28bba2cc12960b9251b8ae2f892252960b81a0581e0b8342b89a2f8484384c49296cbaeabb89e358616f86575656929adac6b6bc8be24896858be248960b82e062760728ca5898c72f0bdb16278d64290ebc,0xb360ba12baa1642906856368a10ca588e2481c268167e9fa8582e8463a08846121fe130ac2ca3c6245e0f85e183e23764d948e5e798189a167e90a7da162488e0681e7e8167e63a850ad94820bb2f09f9060f364da476ba,0x31c9f278c782e0b81a07898a3,0x274a327a0581a072749d,0x0,0x8bcc782e0b81a0789a0b,0x9fa059fa858167e,
  0xa309a0b,0x998d65025638270958d,0x0,0x0,0xa32760b81a0728ca3,0x81ca98160581a0782205,0x28c9d278a32749d,0x22f82e0b81a0789a0b,
  0x0,0x0,0x27c9e2749d2789f2749d,0x0,0x0,0x0,0x0,0x2942c0aca5,
  0xa6ea98967ea322c892058923284e328cab1ab6ccaeaba866bbb067d8e2bcb0a9cb22c8a2eaa31ac2a6ea9212bb9fa8c2a22c8a6308922481e258ae0583a268b2248ca3284e3231ab1b3eadb307ea1e17a42ba86655aeec15a238b3abcb09e631ac86c22eb09ab6e6bb6399c8b2328a63020224816248920784e258ac0083a3289a2c1f88e8c84831ab1b3e77a5a87b3e17a425e3ce559928244ace9aa88a9ac2aecca8c8c1322248ca058908027e132048729a322088823acfa1ecf0658242e74,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x27c9e0960581a072749d,0x0,0x0,0x63a059fa858167e,0x2238a62a816298160581a2a8160581a238a62a81629832058162981a3088e138a62a8c22384e298aa298320581a2a8a60c816058a6068c22384e298aa258a60c276298c213322138aa258a60c276298c21384e13,
  0x0,0x89a1284612892138a62a8ae0b82e0c816328be30892058922488e2b82e068920b8320589a1284612892328a6302f21288e2b82e06816248920782e0c89a0e846128c8be83a1184a1330e0782e0c8ca242f21288e2b82e06816248920782e0c89a0e846128c8aa28e248162481e0e83a072a8a3892058920783a24,0x20b9f60583283a0e0b8360582e0b0ae7da0e83a0c2b83684a159364e856560d832858342ba128564d93a142d65595,0x22b28e25292318a62a8a89d890a58c2238ae2927a2327e2f892258a62a27a238ac9f892252962f8c2248c6258ae31304c28c0bb30e2f2f0bd8ca2f8c23130cbd8c4c22f230304bb8be31304c28c0bb30e2f2f0bd8ca2f8c231324c831e32324c831e32,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x27605832058160c8160527605276052760c8309d830a48320c8309d8309d8309e2909e,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x9f60ba160b8160b8320b2767da0e838160b8351b9f6859f683a12839fa07a0e7e81e0d82e0c81e05a0e7da167d82e8582e0681e7e9f67e9fe83a0e079fa839fa0782e7d,0x0,0x0,0x0,
  0x0,0x0,0x22488e2982e062762981606816068162488e298a606816058189e2f2292f20b816058189e2f2292749d,0x0,0xa0e0582e0b9f683a0d8d64e0b8142ba0e0b0967da0e830942b64d8d635930ac2564d8d63593,0xa0e0582e0b9f683a0d93a160b8160ca0e0b8367da0e830ae0da128564e858360ca160da128564e85,0x82e0582e0b28e0b2789f8149f82c9e28e0b2789f2789f27c9e2789f,0xae6bfa0e0b8a60c8168388e0d82e47a127d90685a0ecbaeab9aeebfa1586b2eb9afd878360b8962983000a1683892238341e90e47a116890a41a1586b2ecbae968aed8664acb5bd758342b8941f00a8564e240040390d875aa425a56bb2d875b974a0e0d27e852791745987,
  0x322088461284cc281e0b832142ec9d88e2382e11848bb30a0c276238922381e0b830c88221184a142a8a488e2389207820a027cbb2a8a488e2389207820bb,0x29ba860b9f6a78c223a0e898c6298ae0b90647a1683b168aa6e8ba862b07ac5a6ea107e47a127da32a78c07990685a0e86a263125e2b07e3590a4190e47a1586af2c5a2878a2c9607ac51fc8590e47a116fa30b51e642906855d6860f49707e358d6425a64361d86af0b51e0968be4364d8d13e42635930c63561cf73f48b,0x0,0x20e846128c60d82e0c8ca248922389223892248360b8320e846128ca32892238920d83a0e83632892238920d83a24,0x22f89223896298360b832058160d82e2f89223896298360782e0c81a058362f8be248962f8be248960782e0c81a058362f8be248960781a2f8be0781a2f,0x0,0x0,0x0,
  0x0,0x0,0x93a9ba880791e7ea9c808a6308922482e0c8161184a248ca298c07eb3eadb326085e90aea1991e485a2389364e79ac80007e939ab29247638a98ca298c080816248920782e0c01e0e84612202320047ab3cf79828785e90982195a56a8e1e17887ea727d8c89d2f22481624202070942683843110caaea87185ca45534,0x8c8c73222488e0d28e0e2a4ca88e2481ca4820aa2b22488e242020d0340e838130508e8ca242eca529a232f09f282242ecbc294a6,0x2328c6308be32,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x8a6068c22389205892298c2248a630892068aa058be248ca298c2298c2298c22481a2a8162f892328a6308ca298c0bc8aa2f8ca328a6302f22a8be328ca32,0x0,0x0,0x8b2238c62581a148b2298c224892078962b8160e89a2c892328ca138c8ca8ca298c224816248920784e258ae0e8ca268b2328b22532a328a630892058922481e138962b83a3289a2c8ca32892328162484e328ca248ca05892138ca32,0x0,0x0,0x0,0x0,
  0x0,0x20b832070960c82c2c27a0b8302b81c2b81e070ae07,0x0,0x0,0x0,0x22b82e25832318a62a27a248a62a81a238ae0b892258321184a248c6298aa318a62a84a2330e11890bd83a1184a3130cbd8c6318a62a84a2330e11890bd83a1184a31324aa2a60e324aa2a60e,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x20d81e0b8320da16068160d8327f9fa0681e0ba0e849f6859fa7f9fa7fa160b8320da1684a0e83a1285a160d8320ba1684a0e83a128583685,0x0,0x0,0x0,
  0x20b8160c82e7da0e8382e0da167da12858360ca1683a16079fa83,0x0,0x82e0c8360c8160c81a0b81a0b8160b8309e81a0b8320581a0d8360581a0d81a0d81a058360581a0d81a06,0x0,0x0,0x0,0x0,0x20b8320d8160d8320681e0b81a078360b8320d82e0c8360d8360c82e0b8320d8360d,
  0x0,0x960581425292058160509425830258320c094258302629025290258320c094258302609826,0x0,0x0,0x0,0x0,0x0,0x2962f28c9e27ca3274a381ca329206274a52962f8be248949f278a328c9f278a3,
  0x2cbb2e9bafd87b068391e489f650a9ea81e6238ae0ba0e05a0e85a0e2c8461184a2384e298a80092e8fabd0f8ce358d6189061991e4961acf8ee93b2e4e782559d992a0ecb4cd57b0683866479218d941b73221288e2b0ae85a0e8381a059fe83a15938b0a9822118487f84c8521a4b67ccf8cccd89e35860f7864fd3fec9a4eb3699c5b2e8586647a128c84a2383685a0e83a0e060967f64d958b2082a4aa2ae878ce27334b02c693,0x322088461284ca3892238ae0c8160581a0581e0b830c88221184a132a8a48160581a07822082a8a48160581a0782205,0xac2ec9d88e2382e11848bb8ae0c276238922381e0b8322c8221184a142a8a488e2389207822232a8a488e238920782223,0x0,0x0,0x0,0x0,0x0,
  0x64e0b81605a0e0b82e7da0e830ae0b9f68364e8364c2b8159382e7da0d93a0c2b64d93,0x0,0x8be238a60782e258a60c81a05892238362981a0588e0782e2f8922389629836298a60688e2381e2f8be248962f83625832248a62981a2388e078be2f89225896248be258922f,0x0,0x0,0x0,0x8221184a1382e2a81a0583212896298320581a0581e0b832088461284e138160581a078220881a138160581a0782205,0x22f88e29836298320588e0d82e2f8922389629836258a60c892238362f8be248962f896298322488e0d8be2f89225896248be258922f,
  0x2ba5c2479227eb22a7aa0068a62a81a7ea0e849fa1184a248c6298a806b26adab96e85e1890a3791e485ba3994e5497acd6198c54a3791e4863ac8214868c6298a8269f67e9fa85a0e8463a0e846122023121486b24fd3fa0f85e183e2373f4fe8e65996ab58dd1b472318c4a32927e9f67e63a8564d94838a92a8c98de0f2bcb033e39,0x20e846128c60d82e0c8160681a0d82e0c83a1184a3183606816068360e83a0d81a0581a0d83a06,0x2c831cc8ae8a529a23892248c6258ac268ca268b0448c83414acfa3e90202cd20487b38822208e8ca248ca23890bc8c4bd30e322f8c432acf88e248c632,0x83a0d892238920d83a24,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x84a0b8ca298c2058922481e0b8320e846128ca32892058920783a32892058920783a24,0x232b2ebaaec2baf03113e2f89223896298342b89a2f838318504f32abdb2e9097e9199595a4a6b6599cb2e238a62f8be2f890bb894c12962631ca62b2bdb2ebaaeebc,
  0x0,0x0,0x0,0x0,0x81e0682e0b81a0782e0b,0x0,0x0,0x2839f60582e0c816050960c9f67d9f42582e0ca0e846368463683a11939fe8482e0c27e0c0960ca0e846368463683a102b81d1764e7f27d1764e7f,
  0x0,0x82e0582e0c8149e8309d8149e82e0c0b09e82e0c0ae0782e0c27c9e8302c27a0b8302b81c2b81c9f0ae07,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x2298aa0688e2b81e248960d8be30892318962b8c6298aa3088e2b8be24896328be308c6318a62a8c2238ae2f892258ca2f8c2318c6308be328c6308be32,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x8360b83207816839f6859f60ba160b81a079fa7d9fa7fa0e079fa839fa0782e7d,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x262749e0949d2789e0960b81826274250989d094250989d,
  0x0,0x31e0728ca48189d294a58be2f8922527c9e8bc9f27a2f,0x0,0xac2b09c260b4a32789f0ac2b,0x21288e2b8320588e2488e0782e0c8b20884612852128322388e2481e0884a0c88e238920782223,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa0e0d82e0c27e858160d27a83a127da167da0e8582e0681d1745a839fa7f64c9f2791745a839fa7f0ad93,
  0x20b82e0c27e058349e0b60582e0d82e0681e0b81a0728c9f27a0b81a0728ca3,0x0,0x0,0x0,0x0,0x0,0x0,0x20581a059f67e6367d9f8268167d63a7d8167d63a7d,
  0x2cbb32bab36bbb0595b3abcb0996b219c6eacfaf6c365ec9675bbb3da3705dfb3ecbb32bab36bbb06ceaf2c2b22cfaf6c3b26cf,0x2328360b8320d8ca0d,0x0,0x8ca23892318ca32,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x20b8302509a0b8302c0ae0d8342c0ae0d8342c0ae0d,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x31cac298a58bcc72f0bd2f8c7,0x9c260b4a32789f0ac2b,0x0,0x0,0x9d8e655930998f09593,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x2069fa7d9fa7e81a7e,0x8ca2f8c2318ca32,0x2070b20581a0781605,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0]

def hints : Nat → List Nat
  | 0 => witnesses1
  | 1 => witnesses2
  | 2 => witnesses3
  | 3 => witnesses4
  | 4 => witnesses5
  | 5 => witnesses6
  | _ => []

def radix : Nat → Nat
  | 0 => 2
  | 1 => 2
  | 2 => 8
  | 3 => 32
  | 4 => 128
  | 5 => 1024
  | _ => 1

set_option maxRecDepth 240000 in
def colors : List Nat := [
  0x761352a98046458374a307954085169726875612104238a56123470975327b68342076345902885789a9115102364145830a79624876715a96a16215491857248765a80324037530286194a54897368457163498651756a287421002364a31725098b92308175478a27465564949852786619b032103958279867454378a56235269074567248a346a9a1810210336892364578453a27863295706486518477142a19510290334796456b95ba817443279513691425980778a5820210635629735845384162462975132614988074a95601207353120974a6862941a87564395672368a49b98252845a707110330568a179244689637a57369402342809a5417887610215371503a2849696035476013494b359a182478862210375314029568a754963a8553a193498651747a876421002354a1263790864877856430956130586a4758979210423796a3675189a268473295673158316249837800104255274318069a9786863705454a6902239b5a8718716104253,
  0x20a4983716557083b6491b324a16875458675a670810242323a6895795837062374268055b27064986a4b751981042131276a976a67b48197641a5193a624805708429809032153985625209873a78064936502a65127a4886479a594103213563a29345b754873643297605a961185a61a8973981022043478168325876a2746293a4325169a593980758760211047526326713675a57314a2285614980796498850142032438a679051149b6687976b125193246b87040842987a032153862a0934751756947b5a2359464382169987564082a8702110338a417506296748360b23796429385068574a18a7510421371034a8295641630b9825350ba34679895040192248b61a82751734596283287b164583627a19761a5424086349597a0957012083827398b74384a76024273056a19581574962a81056104293642a541543786249217a3a285139098876679401230595837365848621542173a3a5416980789296050123744173520a9868763544b3960a806514972648871210325,
  0x7a412065893b86427253b563712a348296598473859460110a79765a92754068a748053625376a04483849681a2951013275917a824389627b567a841524372b5699085413469a670210838637938724156a74518632437569a85952698170103242378966342718525136b473a9157625a471ab965a801042346863128745816a7534253764915348797538900120266a943827501787654430617550318962946598721402341a52309768630743566745140619835a9582972103249410a6358726584875130576438916528492609210473764399478136527658143534a76918495838065010227325a14869074b2917506838b70a1566794917536835b80132248769383157624318264759241576a56599383a7010428687368129a437b863926751268194554875097014023459347b38862734b346972a2396481978080750115262490731865a955237806ba26074386954218765987104213320914a768565745734643957ba326a40887968152100213,
  0x43695513864b381647a392756a1827589685297012043732598b9387242817a35254963a165a48376586709011024547354154378269ba1734392418a0ab206979801236537524a916082636a857236094385046985a71817271052438592438792a758597412a482593607739685010123647583736984a1525429731385412a8079897605012364504a91368727926564726509356284091387978aa110234546256358158642432975a325846980794a0986012173632514a90788529876057649a42908a657935132711023644196230a5788607785646571405198358a7329221036434a9126078545727560342b96348502a8579793118102364245031a8976b7683760576924823659a45187518291020439871478652a167824392614a9852461475376985902100364a93468313548610a60319745984872708595721032657689b8594472586376a9145346295182a93238460110073a24175690865483275613164a7b983a125547a468982021093,
  0x4a3806257913865937426597423162ab549878745a86a0211033589786752738256a576a12931296a408a469758102140332a40865971816543786557321b63156b2a87a497a298021403570965476160148a47316a595a82804827729452103638506449183b536180a5047a63149687267899472103253619256398411527643a214657935a8a7489835207042016560377834b4671053501a67956289242a37965121034837629938704436820a737206a455861582798956ba10214383a5486192437a62519527a6a8245639876710958021304796585378148615037970615438a6204872256a2103498795286b73487562a74625a12954168a95237098601130434510867a296547a351b831964a79382b65481746029a021503253a47098617b536a4782b96215a985462b8072a39875011304428257894633217564a64317592858918663594013027673784b4a37681a42617536815247599250968014203548769467516378a1253721549a489504369672012083,
  0x1352a68974251b397846b8463075a762142699810875249a0b513429a51860733b192057685a675186971864837590013224524a73943278564b236a85396745026a73819759681002146a921857304b41923075867563985857764316012429029451867a316b8375942b6740a53845798116287950b01324678916446b88517ab3612965473560494890738aa92721032105527a36977315642576932a32a84614908a848397601210552814a61756092167ab843b2579934865a9870114862a9573042033a64755328b43ba64243269751859067409aa6852918702110375429526098437a65236905748651418774a8069a2103213765925604b953876434297605918a38719a7056a481022131765815946687a45764a21423816580748a579b920321035a7613867976a23576234a31954a24908a84837960211059721043586a827b584653764a939685244987672a519b012103586a792043141b697a72b56b7914204529219040b886b7850815aa962308754a117b861ba474369a46981528757b9568924032103,
  0x76862b38054432876059735042a58295161879a796102143685a7489375273a5064532749066935418164a32791001281628a7345092b3805946778416a944652397b986078b50b1123342897650a1b450128796623563a290438a2687917109345830837b1654306785154a16307968579849762a2103247496594758652a73842395a40658a1a96814321100327875343789540265a207832437605a849164197a59810132654323968157542a7631a5631974468797430a56012028677465843275815736924328546980809607a50141233987552176448a7652361324759a94846153960013028897548125766481752a3a125697a593647383690140287498738543625754a69234265381808079073501142626a049178355387a325326047a63592879218485791040168909368745840371563065149756475aa4978162102238596358392357624a8429375069617131684a5810024725403768a91b098154637873275646522a90687912103854,
  0x9849786453586702a6430275945983a79a4628710610521379434851458160373097514a5a88726270325892130466549743806538672a4523790696587a99a8745814210201367985385413576045049176a6a98723209627582101438a640732195b4351970266342a0968a22783486a5110354786a99421786387426531b13a47966525917a598708013024685486734837a0516071453a89257929a0668172130249754726835924371586539a617263598846071a01302495468501803761549301564aa426582249876892103738427934687594371658a2513497665a1983256a7080130243628542879621a756434731956288a84916359401302772354943279535b864a22319465798a4987657610801102375892493857532a76042763054aa8984194178659610012374359a95318631287a4543a257618a294617996578014023926876537238576442937506185981a76421a5810024335679439584367053905674156270a294879684210123,
  0x185a2445197623658a459371628605a8b1674820974a9032103378a914526385863723742956a948069a56729a08315702110485a23691704205b13469783a25698603574817692810342582943960b4a63708232a06945586159792174756a81042138619a45473256b47b682a3659a735809694522ab087891740211032796552048934780a49365027651742981765a8a94103213a3566872b53115687ba25423617a90833a979087658290214047a936438562b45621a73974b613a50a6349290878984701120541a3278906526b307859178ab5479652447588690264a032113567095719406a783340156a7268729283a68941210435608345693a75408149015a3665287562893717a213024348753476148510a45069a375270872693195862103243508443657436a053705694a5628a9924786791210123173a426095840537968b26853ba021753146817969425a87214b03082a975164323b5164897736960a25843802681a291043759328476a5014b301827566a2547946052589689187103234,
  0x693545928342875637a964058611584a7416928100327250613a47898673a7038459624825a577926689115102304135a27084967934584a46a2865337415860998105021327214a506987363487622591651832874a870906014325285036a91746b94178503157226498631721958a57a432067a5b3958062523678042743059a995481a16277896102143674596398458a45607235274906a2978438a67985110012317a68950432395240768b68a46543b8374159a0689195021327568473623a2584762463970568512589871947410201347470815803764a1947153066a5598232a684872103295263947253853476296375046191834289471761002582a714038695578546169134895275839870670013224513206a4987b697218403567275144635132549a87a321065346a18079263b2807149a586a73758316247a398015246682a3057149392b7854015b04a17627669a826983710342572915486971567482a491a257686a05482394850697a1032103,
  0x1a5930687427468587426a9465a78452186097905032113245897a603131b4065978816736a25a18752386795a0902431436179a3926544783a52131426a75806b4a979621870480215037168523a9046458374a3079140169726878a6252104537240368159a5628768a35a0372486597118995270610423446185237a098956374b307954051a7268795821210463236a1054879634786a27a1651339a74887609201432516a397825042b53096748587121696a478152986a05970341232a71403869557354626a914285275138870709013264962938507632874a55473062a891275896841076941052136842943609532a864452379068a9b7a8896475715210201341a5987602365227a562312a8673514a0469980135473762573685453680742324590b7615a9721989068a10241348937864642a7385a9356402158281537964a61103027795632874346578022937065a859a51289148761961020436a0487168067435143b167a9653598722a90785210324,
  0x78622865754361327599325486074860798905011243381a4025796678a4656a4865212781538709900133243418a957602b941280567567695254737634190134281865073294a564b9ab56145a92986a48754b2897060870321132a980637145053b819674758211b7065624a92a97695808a432103387a60457391464386a573625a94298a9a1725462509887b2101035a1673824090491736b8286b65a27421a5a9589041576794321083641570a298358376351397a64619a257275086921043435047128a69b47867032a37945b90a8234751866a1104235964a01257383b476820515a467036535489277a189109236613a90254878738a64726156937341280967090134258403276a95134b91526078262675454750a36197981032846197587b84914375261235697a86585a0b7a0846a914203210358120437a698b49261b753654a43186985709b87a16040122538690427153a635973a5507613619872803986272104548235a170469634286a04256a74308693872a193871105425,
  0x754324718b35a74a97635364821804906a739890601221563287918683a614395a28615390736927a580701542415a24067839975676a12b65a1931385728790806502431467a8671958563154729239158697380786205a0142341a4672380957648225b713a6591925438b44ba772a0531062a13479608541769862347396a12854a65298538410312074a31207689526792561746a95424971589878060a03412354a87129306436793756a5649329514634887a97820121057429356b83675454a96283654180706a0972850142137428457932b8a457362432516a0760890876910123454738436854a75157213368152a807892597609012364214937a580698636754319525136a874152189043207742a756895837232a7143265a88070964809650121431a7426085937b6556724aa658393741589079810602132452a31074896673673a21625149358724870802014365462a1837905861215847546214358972543698032107,
  0x5740162a893978283526605245863a57a7971a806110432447315a2980617285318a42954749865327686531470321096450746135471a6850769a8a38372208972195621053436279431496836814b5436720948a9a8b580a77a59506012213564934938b571b043076519489875803616252721034a5672a765492530ab743706586a1a589914818069741032235a3276019843b817936b0454756356988452b74ba98a2a672011031293087654a84b2917a647a646921589875a49260108703521358696395876b35256a15489a2608307079217a0142346a1354078295736519367aa981465842a6597282140031a459682703476525243b7319623a98618a769557803120496a85207134764a8147590305146927867639822140355a7426810934328675634a259353198624976a747801210542897614b71598b35647265496a2185815a07370a992684a0321032697554082683a5b443206a65171a42687a9108497103253476a258b413953246b49635a986015a742809730a6597032118,
  0x3821a60597482564745126845345218908709701323681346a34257932715845379a215617a486926985070214036598541a86434697135543198a87992787020401235675984587982657941324a36985079623876a010123548576876354a1542176a36541288077926983090123544231a0967581b3268507956a445962a1b7495987062810342132a93146750876146313546221495679284395803210781234a5706943793674a4826918751a372968001324525a789582b943741ba763452605a980211b9480a76567043213356894687353a70607569b2983278209476114a2104358345970612a9604a7156831695724ba628475a8495a9178221300313497679518247b53849b35786050589382a6b672a0a9023114674a5436297358645437066a98158a9817257411002237648953b8044705a2345a9781567419162aa0689751023236894174b365a423653a9423516a80790840798672032115385602719a4287617415264a13a542987560989586a07043213,
  0x7a2465396b81475a5431967238096075a9694858b7a04012213176581846357a597632146821a598070742a36084035219385619a673852435a28464ab943a098b98205746296717a5021103328795938672417a5491756233a751486659208012304436891349628482675129745a3a56739862538a907021104481795278315478267a491831564aa479368620312056823a43769a284624163a55361a42737597954012108827506a6b7847638452614509b21845459a713a1979ab62813200347598282479645672495613a9860507b51608733a8a29031214935184568427432856314a256b86a05497876ba7920a902110326591157842746a712963586315b25349a882604310754799712354137516a4246a93808786a892706014235785622687b18a7643126a582a64395794539410312083a6152087947546313710540359687a687682292105433a42105967876973269168513a37a9428768040142359287337584746a5516493a263148548375a792012106,
  0x30541a6879259b5683420a6368902a85747879311510623431a924065784954469710330648518997283a7221503675429528b9437a82349a576651794a6918718050621034233564a389705445367a8329576a6821b9749204a87a925861201103472859a534b978a5238b696724326ab984520ab877a65049011103737498510316a5409751368562539a2670889272103442671a8534792684a42379a6b860598074ba4870951526031213751967895256a5a2673919643a880706239085a710432144a7380165929571062478521b6a86543ba41648a7a7899253210034a5734137685417266127453b8a5786b9689205012304528a6936784127a683539147266a874843a539290701210513a574260986875475a471963582314a61835698420321078527998473738455371a4642169351646a259703210823a471598064876574657264392631a5849319a582031207278945396724167532961543a695a79417325060142085736293487512364a861325b4758aa749627195806042103,
  0x5a537694638572563412a95436890370980682014127461783427643276a5119734562a9825813a569890702310487612937b647238a1276453b9860540a58a96358a20970321144a768436b5ba835607426754a3629851705a9248989a712b201103789686937ba196a1572542613a728079653085014324a836045536b8348a16b6725943b842a195872247a9a569072101036459a278301182a571a6472348125a67895067993806a0352148493765a021475b582a674a65b29b60531984278a9176498320103327896375b587361a23219a64568a04547a496858702901210341289463726a831235167a183456258a6977950312046529434557384622461a35812934679937a6570121082a067431895466b702379a4235048915aa78862167105423315a84679028654903146748053912367a2a7982140351328a765094526a6a17594596a1197485908027860342139425187a036526ab03a6975432068a57472951988110623487105a269437485a130675498156a273067a392215048,
  0x9367838b57413a571b667952b8624a5231b5414a9798286a21000343684690236754a47ba036965114a25278a308b198105327849748095536a78439025a7a682145a871267619041053233428476955370a69370456a6a34145969128983801105227748475840657316571a09345a2807368a289124215036437436594658a1574160933628925927088617a2150349074518401567a3a97410552657926278389a682130348187269323641874135972942183558a65a7690321048055384740a758374561a956280947268a9267121403396691283786a53a694128314a578907486520701542352736085964275a08b2a049675835813a8967192761032144854156a78234236795846953290a08780791401523668959b624856a7429375066398781531473a851102024624376b278a153a4126462153807798a68950901523453436b54a1525629731328419a80778959760801623496657387438a57a63293285461804809306727014215,
  0x305a42967815260b84197b12738a64704924b597188a3509310562a56796573490254ab2867923067544238712914690101358976845124876261874342356913a81459a78690103524796956785a781344327961386152980762980012435385241a60972978b2a3574619246733681459a846805031243a01897625576875406467b0933426589857128a91023147a382014956869564386957a445916a387541707a02183241382709a65362508b97146a8a7944165393981476750021832875364826351271568a36514a2946812387532999010074429150a6837986724761a53365742a84293657a9328850109145674856b87625a416547b19ab40590a428398798a67020312137a5348576851364a22167435a499348735691070122087a183674168573a74216a3231846559759694203210828718479271a53446921a78351642954a6395603120818675314728a54967521581439a8a07067293806903521457946b6510284a6278b376543198a65824107ab4928715a9320903,
  0x5438712a60936872571a64952761261945a388785901203437a51408692587658172965961a2383745970a980026314859437a1062b205164793657a462853949280728761043153a1526084976792b54749346913273584188700132563598170462a574978a36574362495438572908980021316921a5876034678675a629348516923478197080134529821437a6053421b06758b467569658438375a9a749800213122349a67150850b31874967ba567265034b298573861032148a5976201344b102359678767690a644983518421035295664705b89b346a578279564031858912a3186290102374a54674637940a678353547190629872332098862105146548952469345738a0223974056861917481286a291003574a91837602532817056b9b8646453654243259790898702131a326a079584170b8129456635a4794563237594688110307226a975328b7644863a07224760953675129a9841041013583648743875408617533a4576095629587209629210314,
  0x54a6471984875a5721a63365892180708239750123646a54192703854923862536904263058a85774179a310421680541a29736b473436a54760a396a028857162899110235436548a82754b5127a36445796b31398064a7386a95897021012375944518031574b5a974103436987526087a9821036231796986753254761172564926915835aa47980410325678459648438156347a510956272936842b19a210037152387a6094275862647a3917645942156851a3987041032380a527619474093546365a140918637268728a210435768a97138546137243967a538254618072683901205430a514297688496a56734365902368b02a857897151021348755621987415287674195622368451387996001203452430978642685a733a9675025a8693895771428901023143593497545067a3830a91756562824977968328210014627897518641826755419762236845138979500120343a1826790548b7864267392346918951730768014352,
  0x253416a079864834360a426a538950268577915721102934629583a047184317920b55ba7573a298643752988026306119456a18643754758a3136271a4a19685359830987960210425703a431864586170330476a5189587292728592103647a8632864747521a85634972348652198a20996740110353872169a405654542716a31a6549895ba31497308868302107253a12098647867925748636b4529845296a7a429873a101103538796549238756356174a212795a4368b7441652a8020139529763858a6124423a7513a2158680747896500142395a30149672879b86734a7590632684958579615a2010321475899563857a614231796386912480746897200124354a0513879265763734084269534a86928576815790102314746803693807453a7186545163407a4825829752992103164a375414287563573612434916a879a806728901230557892b8642543056a2540a93686519a87627a9780310321467427932135a7853271a6248153a8076896394014205,
  0x85973534864671053749105a5622a987296a137210384865a4725b48437806254a07638651b49a6879075391032127529467387265152a149348351a2076a89758601230436295a4539817b3284756407965b986a43a714098756ba38012102461279a8305267158b3574a54693704896a14898b395716b0312025a40162798384794803675902493582a57a867916510231456389738b5443207ab832970645586159a8769a30710214257084b3749b467180a450961375632a8872219621034582681744257a365476921832154a7938703698014205746955198643b71654a29a34651a648382572890120372853760194a7b4563707a6329b280a9658481716281342052613a4087956578a376593295142682735919870a0321644756756935634a4a6597232864a1807047029501213806915237a84843b3b4a375064056398727a8291210465625318704a957918a35327aa569824375287906830211648423a1706956741b023598571a3851962925437a98678036104,
  0x1874647583836a25762a34415632a807a69978491032105690873415846510354076a318a682958722a569210734935201647a817684465b123b9a4985136875867a59943032102435789756832486725a13972a146986053a5492a68493021107864a354063b32675804532690b74186a48871597951021323587a3679582736815ba29763598513248497a1a90124062a347680159357944358b7292b764a59618238487a195012306765a4645197237684519725134683480596897a0120323768958621737485a6142791356925948693a75013024536a2978104b291467083a5718064257b26153868a9970134256834797364128651734543a217968975348089601202559378824716535436218a39614527947858704901032672195a6384126b5437451a9763806a504a78349759601032182326589943b5885716342219754366a17946389250a0420174938715218463168472a15a276344689a283659709023015351a4679652b3784a2432697510569894805a642b8339021107,
  0x8359879655481736423719a396542177305a280120644a92186037579287b4834325706345806a7921839110256482795685a314264267195342965106983587a0013274543792286b4963218574371a96454582a79835827001301685964695a3746147a91253291658069835872001237424601a37589863580a4975023382649551672a16891032746a2576859562184a3516232596a108493798a0012374952014a8673638273a4350a693869425519a6719851020749450138a67283b6b58a34726b38694255196a7139510207483a079215465b204671397a87695846323586791801035427546820a9313901625b84768576481537047694210352789583576572a46146751a33461928002805960127344a5017396826879475064697023328a49558a5a611102734950836383541680a4307165952682a7872657912104345973854183506a41403175a636a2894827724092103657542a49078b540b3843297605986385978766511a9102234,
  0x5a2309714686914b84b314537612586a4856a0708935903217232a8019576459487b102663767b56203235a48728110354932a89751604b420168597746257946052753689a811033424179653957825826a431473a2659398069a6b788527a30210146839a378b574851635a71634382654108976b59a70214028241063759a9b37176a585921763386594b871348a506021402709791834087153653016a9482b5822467a689721304568687945237a46749652343518a9a890706721014235428939364852173685437914562a688641572a90120374356926291853168574a2a4691575a4892a717923801403693405a617827865804723609a4b89563981477921610423537985834714086533745160a562a597209628872101347483935685627a4796a353485621783a2075690121049820145763a672836a05473a9328549678b6119723102054456924065833428067a49765a02825518398619779102134920a4756831b307128546653679a25843895687917104302,
  0x98348175a40786319061547352367a8398276592100245874937847235a86396724058651415198349631020275743834815684276a5349612375957839807691012024573864325787356439672405865141a189436781002298953478601087541634a01659728679469328742103257598353472a8b623574293750681914986731681002547697480b33826045a62a07934459834596387871a61052126873764ba531780490451736563872620a82991213045657845798b43384257a615069ab360149a2b9a48379378560211024a38617218541538742a691257438532497865a7060230196854979b6784274563a74291568605a5410193873a9ba0321027938454637476a013065174952672820a316a982103455794a4250b74705362a90637586519814863a789a41032127546a87539486535a3174612643988769749805a10321026584a48605762ba78452379068395739947a35816410201256084387413547084097153a869872326a72693210145,
  0x89765546310816573465710aa8872720932658921043435724870496340b584329760598a17a18a6368713910225b6859273604b537a284523790696312a99186487473102015835691784563a86251744725163a3b8139454986b77a902100279653a3754b2526387412b4716958b64a4833292569a80110073884156903a564814071539686527956280377a2103243584761335068a7140615397528674a39782859210024756834954586230723a59476165a871371629981030245748a468157a7462851239a6175659838702963013024674983826554867a62354907584917479186153100232645835736448576225736a0b184a1389214677910032538910a754266495b028717a567a306b48178263210534526a0789143430b128697836950a268434a56817591043721396425870a253b480679a84241952583671387950134266a9253108745b1329470874b16208343185b98764a795053216567342718564375612a95a12374688706498345013029,
  0x3857a83760b54260b3732905746613a576184a599810241260434168546178a33075469129257a28039869721304565a439587a5b804762475690361979a28381629175102034342869251697528371a44127965b6874a6a7359815014032465a1897023695253a69422648352784790781014356564874385145861703a04971358872720962a59210634439a765823796143816752621745a39959647582a4020318783643269851513a472824715639685a261942985001403732587a2731586583a72142167935581a446972a8900140363a12805769497824656549486529a54387768001331286153a70924b7016253497a544683709458258621031741385751684723473216a532a1549669a7942657900201384850762a9313915207b8676a64746588014755421033232a97650834278a65534026a7149675269831830791052142576946055ab6748247206a53182a38193768a709110325425a674609257384ab4a279036651182a7198609873103254,
  0x2a64738095134b51076897682a731843a7689260505321465935872a2357864542397062687193864197431020158998476143071568503149766a052794698274321032556432423756348575423970628971958671896310021465032a79184b748231509684264358265157943778a321064a2b38097b4287a635743062a8912958968717063510521478465195835a627834421a53670a6084793a94867950a0321124596877384562843ab4962753165a85104017b36a799803210237158648562ba87b324326975156308975a64972309a80211046572a83605937a86245237906a592a348469757143102018872491a65037b164546835a147936610258ab3ba989187740325025046172a983847947a366a5024352a5798a16198651023041a490837562756296b4855273642b5a98710a9769a8030321145a261478093672652467392958832745a70a81013546481a2076593b79274565942568498751878a06013342430a2786951b308127596674654a254590a368198710b342,
  0x341a20965787647a2a96625841478135876309013542285901a67437569847a364ab2654381987589070b695403121241a9203857676376542162514a487a3987650801394214620a583793765475836542ab38965414987b937680a021102462573541586324326a3285496807096470593012178943812067a56537676546524398345729487900132187629695485a6424329532a14958078974578300123167561209a8345498a8613071545860978663a7592104325092468a137106792b48385447a6b5984103a8317a70559632610220349157a68683463572574a92609a7834789211061042357a96520148395343845367514581a7267732998210406456027318a96795374850137384617460a9865321045285a2746093156b92613b737569534869048987a8037a40122154a60372159859826782395a042486575a1396a10461042374701523a8966709354a375a1408a372687298342104652351406a978736526a27916583378152879605014324,
  0x8926651785673a746912381549a838077a206401423521680437a59567414864753b12645ba987596a8807093032b125a6342710891684235717a4531926548a6795760341021a2487360952657825861764b3182953b5a49a778604310242310895a67569723148b45a54396287893b7a980603501a21424937a160854871562781356a2891456962538703120431a47259608b97863657a4615998123655231a389701420464a80752931324b1870597ba5326053985276821861047348421397a50662151568749623645985174248303210716985a457b367653a84537628605a9208180479ba239703211469a4715267b88b5347432765a0596790840483a8653a902111203a419678527b9436872b27b90451ab920b4514368208791180a5a6832874b14678a57a6943256980709268053750123147564a745b157a3642a651638459980709846098730321126489385263674a573a424586318070680a7293014215876949653485a1572363659428807082607a95012314,
  0x7598971655428643657a1385142a807729083901236486a93401752b7042163953938416a9508716625274038429a5861703520b936187a5746645947203872918610432576549549635284763756049a1178926418a28371003256743934509745378a47520665189172b1a289a386510203469825584925264a8475603218679311836a7957100324673a5496288354675437061693753a98172518910022490561327a4857b265b2a7042a9048357879863119510432643a20675981178561456a2693748516a3875749398a04032102a586793782a48506463975165a5749921387193100224650397345b4671053051765622a988a277a16832103946a84678215a178257a6849156a7930786320490142351239045768a8694546ab35a952a43689871980773605403121294120a68375b17583786a526a33859641498796a39504021b022697a860492a4730b4275636515913791a288a6785103204653a281b95a37845693a345862108479073708459012216,
  0x50739261a84819362470bba6450390146585479873758691213aa27169226583487511452679823146557367a9080312040a6152874935849313a105403856b786879763a2105429a42107865376265259165a13938257a87690801423470a41659382842396b1052a1753831659275948774b3120614678327384637612a492765316553a41a989852090214074762541742a656374299286534083807067a9801231541576823b5468a734726935a8605054a918693770a9840312128326a74879633a4b4397652165b9a09875147360a590401221857629469b24a859a236426945839807807107364a03121572384954325b76b286a34976539456a0845ba803a79761890111027529316408a102b98654370849765486510a79783653ab9432b1029573137649765a4546237a31894524908b97a238502110624a10368759375648a557b643132956484987a9687a030121026a69147425717a3692434618a9508807307826014235302a5784196208b1976453b53a2069329084087187165432,
  0x87654864936758a571436942915a6807b41a3597803210237471956b8753a4301a579962558722649368812103043689221567837645a62915734898a134779230501420637169549678237264b1237496a5b645882458390a302110756428469528a35472a61128563a98070789396075031214364a954987347506a34705b268651a3262989877051023145784a387697365454296313681495490887b765a3021102482376a1059965717b5147596a5218b469804876384a30321027628931756b53167a297643519484584359380601220783a052741699304a10574b4391586286768237a2104350a6352817946583b137a09405816a72679326482103455a032984167674868a519446958015742a372562103395642a758428a65462a311895362980706797830950321141758612748876545234691246153a7369a58070431026584a813593a4465973254386210a87907370849501221664728652154a34271962651a340877a3908869014235,
  0x75496b55a64243a962532914a88078974578300121363a48205619778461796a6a2943497538827680014325a695b7558a6472465972a342158680779896300121348a9468075071360b351679562827a467a98214321034542853496b7402a5427b0539651a98431869278610a1052377546973968424580a49260537651a458a1760a37981023122963567243578a9726450316a82138989741764103025769423954b75363795240686159853161a87378102024542832719454a3657419753267a982861865907013204534063910751a639417605a429257aa893268872105344359170403568a40719a3685628327264a87991210345958276279514a51632436157aa970576498823601320443a57b069420a5652637a0468a11498981436879751052326a58375146187aa49751365835297874022996821300476a59331974b4726b5539746219a6548432536808a01210769835530496427a6832605974865149941875a370a102312,
  0x714a38695024676351527639314562751484890312072685345b238140a64b136a95596080574aa74690987b371321246230a5817991b672548a5476914865b89a3476308b9a35732010293a214708653b7a4066579243960a857198a8623711052349564382107a28768325370423806a5a8719b795143105426405817a69238945736497b239204a585786a16780110523456734867731865a576a39132854a94908b46a73850121026a4815267843379612443a168909889060572701423546296515824a43a57923269458807097470835012316716a529840364354630591403186972687a728a213045251843a70694867a6945254631725183980687015432567834383567a10b504a163942687282097619a210534865996558a746243219a634965288077a578310123044a05137896278654034235796348602a8577996a15103214758365a6842343a1659342958680769725798001321425a91470638741b375922861a3852749679680014325,
  0x789678445726547193a38265498070a280936101423535973869448207a3632460975586154a961877a8031042126874b1586538140a504967318a3872720962569215034784865158762435972a32a548980709766093501321487643189458617036047593aa958729206721682150348545673563748a432a95638a15628072967981013204673964152b4a46a1923342916880787a975860014235716893425b43716a8212a74936655b486295ba804102310737458460552ab8043342705a94a869b9163786a97110235264753529435678429375069361781a1684785941030226543775b46710534051a76562802a29a879168921033474a65688ab412691534543612a7930786720890143258174967b76b83a11475b63521a638980487a56495032102689214703a5754a635264b378936541940b068a59887903121296a73597824635476a21142953a7456a390867385208402101967592381473158a21569738219365573889706014204,
  0x769573827635b57649311938645970404a659808a03121293ab274067463b843a7506965198a25169730a21871053248a3864754076515741609a3625a09729382618721503475a84057353780b347056a284695b3116a289861971032247496572964b335627a4114ba53699684390883a857075021012a5937904665274a033240657a51a44976893185768103212297783a42673856239450ab581a9158716492741032065799368443a56837459602415a18925728916431030274657384a2578363967240586513518418947673102209768487b3126843a79412653ba0456058793a94870956a03121227541a72683494671a2423196857389a0789060142357563495328638a7243269751805a997805b648a2037960211145a37319446870135016a47562908aa28799283621403557682659447083a2740936586515a43619a87189071043228647859867a557964324231698070963802a71015234a86719576a532357641548132a089807093274015426,
  0x263548790a1175b634a1462957a936128879506725903032184723659840a16159336a74742165a13a254928b25860410375823476109a672893157491a46572986541a543276012038124a07965836574948b5a326a743529619875a09678020211342309168a7456573726ab35964236508a857498790210423154a91026873768b75a356168214547953276890132049418a675023341b257806a67583a6753956424898947b29a2100312a4801756395b94618703476276a640593ab8278941032518563298597263438167542624159a74a95347a7b3988601200157892346b074267035a372a904551865a9389718231021642a7614950837149562789231645238945149656031027675531674417a586337269541a8424a8923580601320797847158337186a5425394761954a864253260901320786394365141a27653341529a6557893678a790801220476434786585126743237146599b48183659380a0122074736815037814a340a195746227a58a72436608215039,
  0x7a238109645659b63a673594519a89257318767020321844a651987023b9387348547502342069a8578a6597410236198531670a4258b6637a92378569a143752870396502118434a28670951159b807642652796461ba812537a7b950303218493268750a416b4180237557a8965a38924375299067830211645437621498541a78643a9671316295aa28976401203576987039643278a053940a65269a11754a6913832710528484573451a83167055063914743625a497082a292103681752a746187635254629a14238165907806975903032184712a67568414857629274651362154a25b39970410386279576584431276a9a746522891546a3418870120392a9732495b638576a496703256511584797132688910320456482534897a670b3432976059568897418749065a1022319478a371464a61583547a60156287a426893527210039387616739558643347592643621899078980702ba02115475497362836a5454a63922985436807063058a014271,
  0x261a5780394956b34357182a27643b38615299076a17501204834796152867337126485126345a9a488548a519602021037968734b93146710539051746562802772868a592103a473a2369253854a5926a742895436807b0753890142616054172a9388725673a23906428395068573568a791042417285934608b8a7503424926750351367253819a897102164876b128769163758234769219a62153548807b59a02103479063438b1358617045091463a98687226758292103453769576829a28614349257a134629589820877a060115343a5479681026545327861913672b1a5238943a70698a702104535187420a9676845a263b29657a34352961958a87897201130441a6273089536b1208759ba845706247152495361887a021436658a48273574365825729346319842a49083a577902106114290a3576898623b2a5651694b7382654a498248a5790710315489541423187a9a74165582a9360a369468520123079678497354276a57a6493368452980708206a4012351,
  0x4a120768953957b8865325932674318946a47346a25a90218015a169280473390b6741827685a6485130787a922103453579645130671a456431790a5a252788076968321032459847873544365a134697105562723a498a387921002685064481593576180a5047963149687269354a82103275864262489753243760b847602a355a958a7816097101324289734376842431278652a9164735964586b53870a0110298932541327168b4937a2684251635a7a60987501230484738b7312675a57319244356192070608a9680123459538439814675a57916233825146807280a5790123649035a167482672b564762095a42386a91987987103102345359217a068467286847327a064358069578191329a10234530561a279845479637ab4760239ab02585788596631023416409346938358b640a90317645584872a7957a6210321986a5b97850423a42058625376a044694786815a9310132775a867658321431756a92a613458314a280379875012049,
  0x685a3893674246a50375327490664987517498528b1003210a169257834b31867245956365a4085307179822103463429a760851894017b526605057a06ab35b268899312434764a9843159a561708390a56431846789704726a210325875964786503925a70483543269076ba194162a574101328529316a780412643907b83b576408a56b8517281a975301432642a83905735270864649027b5854117264178983a910523640a74859a0875634430175a6985582267936827213041418a5353b98215234768329564a184a78674712609021035a8492895074324857452379069568749167836b52a102031760933974545083634759601562b7a623a829572101849308a76452123041758b6645267a2a5435826889931043075a209768431348b172096572560a4963234568195410328746a9738150253b210697848356936158a7982496502143767589946053486507a23720964551b8a389718972610213438a576782474256a3576243a31865424838997596021001,
  0x4830a6571927b15280936a65651465809742987210334506741393a054761437160a565285462893774821302a76489831954657014903157a52507827a496463210328760a338795450836347596015627986234a9587210124281437a560939b1054867654b34a56a52489a86708973012321597254803695427860392307a466a89716197a558210213468547438695354a20785423790696217a763a195831001243a564782091b950124687846762a28043792689a7310435568455913768447826531312647599a2a947351970601302870a7394160a71534436150a9a2354224897687521308679a873940523476058b2367590446558128149a8731031264236895187624382657121764953a57a943651970401302852876a83274534a16572237649516a499486539703011028857a2236845852673049472053a46379134198598710012686793893464067353475960156279a320a8298721015487a93268057a283756445670329532871914a30598102146,
  0x27a3509486169886a22754651a32874987760301432596853608724628b75a324960357a9587171432850910214628493b896574a83507b3527490699734216734688a10052183a659701247401632b5946565331407398782a2105469236a715084450816b72383626ba25379502685997104341546a192087331b829706458b75a1a475268137059014326478b3780554a780624390b5a7a11972a621b4983491052368a7b859157a1b8643945617a28403572603265821304965893476314671053905174628027823a997a682103546254a3890b45a48624523790668984271a6737855910203173a1598604269b62716524a2932741a938058601435736a51094872694785a67192861452738870306013245827a634965b4760a825692570435858238971a6709102314760a343981358617045091763a687224a6758292104359a234758061142b087653654269374a95753a862a9078031124109a872456345b7932806a21b8763564726948543a9578a9310201,
  0x40a913867522937276a342576638045789aa56904810432167531a20984549883a65476024590a577b686a9473102321732416950a8654b4678a4a96535a698577181720931023244a317026985856157386742856349235a87076a09031124543a9728061b63109274871857a156948a352866a70930315244852173a06973b80926516543692a95457392868a707802131448195a6730279b821056336b2a346a528546479b9785789401230189352687943260587243597066ba871a5719481562102034605812a7934479865a8347a023406985787191664a1023251a40529786352430b9786b762495b0a268594784a760259b10331128a940761537965367a65474851751832869080a9012324327a10548696727a5826a1681438274a876903014325321497a860572510b48696a5b64a7a84875328650327401939178a45379b83a7504237264905156284a996874586310302189a5b382484657302632a04b5319957818197b67531020465702146893a6483630a5a542643b59579872a79864102301,
  0x941a507238676417a65936281394197a2870986050315243741206a9858721a6b26965234848759a8707350609131421a950674388536b748a537964231458aa499876530970122011a26875409362845318243569918254a128a7750341067539439714765a5716336981458070825089a60123249845263a07171265465b27316a12a849659a458483031207274310a58968b7331686168154a45793287069a050123242304871a5964507169b836a56a28593549b26877041042318351a426079761b274657326452384964a85852031107682379486851625621a423865107093470a879012345897365734476a557362392546880702a908659012341315940678a2698265a266821b43587218779030143457426865723875a57264293564880706309a5890142313a54106789267441276a6a8159452738870306013245512a39068748b621947033b426a05791571987863a8260143256725013498a8b753326b44765936a84929875a48527a6021301,
  0x7583541372a6467913aa4318297050a2609867012354769445986681592143a42361580780730769a2012345873643679462572496339865a480702a709548012351419530a867297361875a6763145a13268499a449887030220157a967b32836a54367a229856348070630579850142413a954160872b612487059319468b5819a26738076014325840627a51930b57129634a52a6280939a0856871421b5437584a0729631b9321680746520a64524758932819651043873678984693476825372a4631954a8980796452a750213011245a837906b98474659762a51432169850b316957a8202130435a69704128b9018524766654485137084598262130379845627588627a375695986432770a4a5038960143219860513247a76422a7b65043426859918671b98a03104235756376835876215316243251a60790a09588790123447642674357a58656493342856a804079058a790123213a4081265795b476b55306a34598629a1761798803102324,
  0x54278632574b53164a63172a548a247967883690930112059268749287334a8762375a0496b57158893613259a1002145319a02768482479476587659a32421586a93897a6405012031582376546298437561321b7a69982847673983505a01120446387897364a562974334985628040750a67950123216498781465715634972432165a078040769a8301232556097468513561745031746ab868727298294a321003576532267498a56154271a34352a6897a9807860950112344a152076389b98385679467532831a96447598765304a01220187154690a322679b83a273594634621899a7a80308765012154461828725456471231569a128643549a7537060312085692541a861342679a5543186a73997680705801232457a2475814785261a39385614a807076803965012324371240568a9672a8276a694153382791876b04014235654190a8372974813718416327a9835964aa57498660302201536149a5498733a186747259361561924783967a208021405,
  0x940853a162746a0b62962b10b2a149944078975b8a5108a52a60173598453457364207a32a84658576a9769802104231563749768458527406343705a2963a8a2398419658100217578649836b472638156917431368452a37409789a0220153a1429850765648b7643254297a3321a59894a80769850120315a31247608937125976aa3465279813498860701432545031a86972587360a367a426a904585749375298610342123a516840797726ab79196812432574882a503015436583a42790613547a6a744326598971329786080143257586448735b8670a50417639426872620a3954821053167851426583172b372654a43856a28907169a759802130453987284276b18357a472a653952a4391a6865109801320437658574839320675647b50238a9158289361a60971024147540a487535016a8a036754984872246a7852962103314757983143751a5371a9466a3584226084682592130075463894379524a387639216547657a11678589aa03021204,
  0x357a51967445b216a31376a4523694789467831908021205647481806714535431790aa9452799807226a6821303594894875343875062542093a763a58713167996085102214567426480958427a5034970563a3597839861968a7102214579624b876378264576245395216483849089a5a70120318759768256a17691432543916a80307208679401423576947685568714394615322359a8607898070159a01223456a9846b65481703306791455a98729207215862103342789536982a6753273596143621a897a98068703201415456a49948735354706a24260a53786a9733871965081022144128746372684312351679183496258a67a90403120527635387a652276543a52398460a9604058897014321569478964736547a0325326049a3b97243987188a610021587963581b78736a5216723a4935864143a409697802201534158a9607245726517a3b27a6499b6218a43570415960120386351428a079745728674216a396384252985654031107,
  0x739486052523786042360a4799685714a297a196831032154854137a48b5962713a42819a35878940769020152369667481457a259617344236158078073082a690142357949658421a657394613658124807082607a93014235978342859a286750349726035592583713164a87a6102014803431963586140740a5973185a87276924a9682140358a553798064624578a3342607594915783198a07321042165a49687432327564854267a3291458687a807699501203187368493b4680a742730695a956915838216a701721053245869768346710534061a5956250a89284a7219721303475395763645a5736924298564380706807a289013421625847653436507823729604a51a8529389718079610321476343891358617044061793a689872240a7582621403542a897439b431b6782397126455a57883697956a03012104358348795582706a34970653aa951742398619680710221497642348b342a0756497320a569215788936107893102514,
  0x564a8694857328327a6543760459aa4982539871731021606587937891424378521a61735b9251a86705498a401203625937680a41659744378126b21735a9a51482805498970120364a51328097651b8906732647465489275917416300132588a461209573410b675932b68576485138074572210394275134806a95b3960748183a64259474158287930013265362a9187504796b8501423b120548ab65128a536473990132766a25498710359b317408232140687b45a941578286379013265148673934756815216a3474a751962a3889539860975a0202146594513768410a5037194b4a82594980726528621303764948163836b41439157a63955872276048725821300a569542876486b270aa2967053832395a1813475698102014496567b4a80675434731509a6352097942826872150317a25738064b6427a5039340675a3a8529698715896103214453927684136187a2249167a5a62134487798550601203953847684a5670330715a6965a275a8620348792213401,
  0x2318a076954875b901463a67b5a362149237591a860570143828a3217546091b92076453786519a4654849853786917a0321021a5283796043b82705469678b614365414319570987a50123828653a7527b495128b46349376521398064738a674829a021015458732b53841275217a6849761235a6a4334988a9710501209647688764157381a2426a973365142a807945650123097352169048a564976a0842ab793395806485741765102312704786455067813b4301679aa295948224973182130654769541ba38176547162a46298359030926074012385a748486514657a572146936581248070827065012339435a192078676957506447602346b5298571a889a11023343164208a5797646753249565283a375948876101432094552386794a3274568694073528295148769871a610213085762b98625342560b7534729069842857a673a918100134536427180a929b0164783647723a2a053598746861104325750894689135a6170890417563624872829376a210354,
  0x24768a5468759104b1a86356793b5296a89a15719703483431020298751a64782b91425768a316a75a98563b314576a90449383201025806720b48986753440265793651143758714a06a81932926154a7b619834875361975234a986057a85434a9869710321025692848059243a80725609a3486517b8a724a945731032165942a945376837564432976056a5b17a86819741891022037458376913654a5431769285613480797685a3014202574948961471585724196365842b8070827aa501236350a248796314b97564526097396384057a8749568a1023124129870a6536789566715943654a143917590847a0123829a534712608b21805436785679449685237b52a986791024103405238169a7b5789647268546a17998563ab75839a04413b301202305416a897275963562a370642896a358577a1094310421873521a8094646287506447602369548a85789179a51023131a3820564799564135664956a194349583187a80a032172382a970156447597643659736549143a18590876a012382,
  0x967961842423658736951745428931087007960142356874479857632a41245973632845690880067901153227304a685913734256a8a290b6456398427917716010423593201468a757348578a24356b0932954868796174510021362a15987304129b4750833ba604875457a423782836990152163962078584365072237a85646529730a59a794186910421351a6302984745734a68940157609854317862762102353a2018654797658837437a4965542938674621510021393765824452817363742865129a371458486995010237342a718609554317582a6537949286185492aa78402106362a13859047478947a579253493a85628547106890116321453860972a349b7650826531a67915684ba72391897502104312697a3804542b3859706a67b975a462538295481084901163273a50689421b90842615304a1627852175b63439674235aab190875493541476813a3921a7556398247a94026756012308245310a876976587a6743a242165838a524987951014203,
  0x902351a7864b2457a6a635049429065a973876191510423847a97865454386427596338564918070a9078501213275321690a4859838347a42a09395806485741169651027329708346831358617045037614a46887224752962103953794868145607338b1076a679341059544921869782105327435a062198864b736a61475249ba2138947570690218532643a785109138b0794654357569241652b392741678a021803683945257864315367418239421756887492567021039265897519446185729324765189245684869700320136412370589a455231768b4276a989641354688501203736987715293a8475642756932916548a5698710130429036582714a3765317a06b950931a5b3822658821044748321a6570995278674a5a719562839145644868790320139a13270684554628637254276399264158498850110375a73416208943967287169a5463182165a475987580140323a9041268755698537665347398456278972911100243,
  0x5a2413807967883674476590332560a98576a91815103242381a6495637234a82543269751056a88450a7962b87490211037698383176465701350b1a4956270a429762a382103455738986b9744760352390a5478651519a8231702a8103246875685643487a1567143a42351680779699485012302579338674562b8473a962386154a807297086101234545729318a0685b093a3764b4659318936542b8797a67a4582100123072165984a5769735a82960449680355783a1719610234269582596704423580b737602b4558613a9728a7a961021435a7384739502654287603357049b28a189a6846945102317729685417364371682a39264571925a0436974301208596385379461842167532197563496a783a857090120425a968327104367651a40673550314982398586a2140277315042689a03588764305764301a8927978601215423346878532749132a167589167532465899785060104238a48765a768543367519442368599070890716014232,
  0x763a5341684531860730a6597122a99208687492105431364798a502295367b084ab41086754536a8524837799013216790436383846a7014309716a5a6259787262489210435176943691874a53946253146381a2a8752a5906470321085647a547398075a197314065a46980428715893210362693727458965370a443297605896a54896b80a415710221375089348678614035406973164a27a88721269421053578695649587354a54627a14385169980387ba763402110293a40278651174b286a94621371836529a745765904a303210842a108967533516b7a586369b4435269898754984073a0211024657a18369b24375286a3527b149986059a74a36497530211087569284756354602a383526a04741a972a87190684102135693947556817434735961326915a807987584601320275a18696341268735a59172a63a4098054a7349690175032182186973135849254163a897235461635b849687075a042012461857197824513247a635297641468a728a659509023013,
  0x57335287b0652a706344790536262a3816184798a9102145625485428b982654703239760a496185a184377596100312897364b754895728463143612b573980695b94365a87a02101235485601a047b1536301457a8942578263979842103266239838976545317682632519742a877a409651012043826973567238576442937506698a1897142383110024590473951406751385301679a68358224879a27521304656987346790871654736950152958270961824a210343640975738448365a304596715627a9289067258210143340657928a1b902187546673563a24853784681597104302876287634572138a46351293269541793097680120455832146079a49387346b42a6079395860478678a531025123697857943678a0130915746562279a4083612a210345946a78495643715a3907614556252769328878121004354207189a36b4906281738526b955268235879761010344b1a742386905b29360857473254a56374527498098013216,
  0x4657a957238b1573a62494276531486339089b680724a0210155496827054b4378a64920673565157a614898a970310321267589597640715a3340a6197268728263a941082104355a362475b865370b443297605689a78684a909415710221368529365047523a6445237906983148a714986a27310201561a98446b57945a7213831257b4686508a7847936510a021032369397658653720a437406a25954b18a6817280197105243176a4763a674832526b37a983a1564104975929b50321089738454831471a083067514952672820a366a972103455a3825729044ab0372390754a865179861231795a8103246547a6694258a5649465a32432865973980773ba91021108431a567980218769645426a573983415ba1049759263a032108864a2b9803482654a45237906536179814a736298710201531950724a68761b982357365724398621850946589a0402a17367a59176438218627a4347231956583a3904498802961021057a56879978346152847635476293136a4390848b70955a021012,
  0xa694174529866583a7415427613948a31908678b0755a0210324378579b4341a7285b37259164986053089836605a79a02114269857a394742867a533425976198605759843b031a684012102a654818935764371265a352a674986570a443889a970302101279485634768984257163539627419a0b87563a035a8940211024687a38b53694538762157612b346a0b3942980945a85011207954a265879421865a73472596a9860570986a8407b2410121336354784578324a275331256ba998605708a84790a24910211368641a77594624527b834927a56986058091764b052a89021133359a7281406974b6842a8b75467a33165b389468a950753910021246a78343257b45a876313b25694786591a878961b590402103231a2970856451b2079648647a639b495354378687a5010321a2309a51827468b62074195573570a2089980479516816433276a4874523966583a741142a65394b53390896780758a0210127283706598427630595302b6415a6a72698414879a105213564a346054327a08625690a3458697aa7398894157103212,
  0x785423490855480b32732756a0461758621a987a961024135748710940675831a301659465597822497a843210326769a8574893857643295740661a81956132725a100243539047a16826904687550761389169a329257482104530165428a973b532978641367405a824b92518368a770502143658736b75508167343495760129285a74023198921304636094451540816373765490a2a28598723157982103465873957843431587346971052897a24a98362142100565a4312760986438536a975864a3527846980710143527548346531358a170450367149a872240979268210635587534864a075861306917542873492497816922100536598753648b7605130751a642243799a60817922104530a45876213949b215867367a052968435097688741105342923a10746854728a6467a962544927587589600132134658103279a67825b4267369424785328780a601341557a316809426b4210987358a65957543828a97740013216,
  0x3790518642a56b8638527a03625864a83477190175104239135a20784694675675a63a45943487531870a0698032112261a83794050547138b961b78a62a4956b9539478685a73132010215348702a698b93076542a6b4675aa815942786807591024313421a30678597938a67267a95617521486984050143320a3841657924b9567218353627096439807a79416810423542597ab8934a8521373416a752865037529793a66044b01210848673957268bb485a691765a24a43a39807903624789102110572403a61589589467053956ba24865a7893797064110423242887094663278b043740269559145a2693818677a10521335923659837268504643509a218a81a257984176671020436a742486037824a63452379069a89371716a912884102055206a19375485493763a537a042453685768a816179104202305a1827469562b457a8476023268485797681419510230331947a89756457261a38419526b33864359684787a59102100238592a6871235953178642324615a7085794a6b907681012403,
  0x6497852049b865a074275636517934a9813417a685103202576a68132876415472623915a8a738076089940142352468573a0914517317258329b4216453aa76978546083102632819740a5127894516853964a692541724a85697032103720631a584984566507356424b9a0818773a76a195104232754a3675935674543a629864318070680a8593014212674a485794615857261365812480708270a596012343320687149a58240159b76a37632809372594686a8110453231a69487052851b2067496739598754213198780502143675a21436089251688623a2379146185a37597875460314023062178549a497867a8342a7939580648574b9606510231231245a8970642675354a793716261a3594881658290124031234a768509356b927048b5417086a9195183846329670143251842037659a54389617a571a3646b538719a4880907640235122530a976841475636277649548562178824159a10023325a87061934567414a683473b92356a8a958769040758031212,
  0x6987a548b98645a2475603218679311a324684710032567493536874817063675415628a42497a1a29382103055973a4208794a65872705a410657519640381a4b961832323a02548716967184bb3753765b159684a1837320989ba65a20104258937342785864034639755689718a173944251100226746838317446570135614a56294a72798a826392103055a873524b0986045a249065b5948731714861987a61032328169a274305475139346587491a5326ab5b783896987614a2000127859a49b7178a455673446123588079083504a6690231129061248573a3738650517436084595872987661210432579286587b7365a564a224a8536908480707a6143031219547a6375178a45271a4546a13808307058966901423223a90481756746b17658b349425b368875689a0a9a7040312124263908517a97656a51a465842917a54b870602980243133a495861702482752576491a673a264514a6a58998013203735a9084162683657aa1628534372a48779609014235,
  0x6258786471478625172634283154aa943976080321055679879655413457196269183a0877a36a085401423246231a790851527b75a49376512861549a8468649703310284725415872a72346a59425863a347966009570123188157695769436328a449362a573a0854871749a950836021102675988347527614925764134125865aa398697041302043587a21968b421976353657a26093590a4688417105432364853517858267917236aa4186594296859700124032351478a069541276524317968962543768187503140292a45168073b413870562a1256988714aa47399680143253a058672941b4021867953597234694975a37a158010432670a8169432534b925086153966514407538a68221403715a69204873340765b9288756485138014577622140395268a396507537026720b64511849267a48981a57910243337a25578643430b7a4675026518137914a8a509489102236384956437858430729576458a71983167422951100236,
  0x314a8026759787423a6165418347253a79895001432667a14839052756816923425638a781299787040153463806584183641745091376652794a3287942a69210305a53877469184a8157453976213289a287066449013205390b93710a81b63a71460524687594869435a872105327340195863745a03917645589458722648729312103068597339715448a15754276391828753460a2948012306365a7273659316578429157638589aa4179063401420234186542869335768a62a94531b5874987653907a402110231487a82769567253435b9a74294514390868985027a3021106517896957876a5927641486a32580704a28a056940312138a710452369697214569b542429568a87576088a0a7940321137a42306819596b832477b63a543986104a8876a5754090213124208517a63997835a836945243059a871678a156041043224578221476786515172469382165448a989507013203157981625b7468352796312831564a97684507043102,
  0x827614b5465285917642429635a8070a765a089940321133849a7597583656a297334965a8908480707a4561021312745667858a4176315a4245613a893079708569014322432a1695078176462a55379641298145b89a58649703210359427469487165291625478325491759a786080321037a18987513587a2412567a98625415746964080321038745236109ab465a83376058a3094675147981673810542230241a59768b28764546579362059a857724198601104233367842385445876321391256a750a86247a4769a99805012103567893748256327a50494605a324a885a3987147931002169463527a80134357830195408156a2778696249215043914326870a5465b3296a952641374189788067015432567844693581760a50491a37428872720939451210536547976b5a347864291653368a9458079475681012302876265485a18674739146514268594897759200321035136a8079428783465467152939248517734566013208,
  0x96476584576a576192438265498070a29085710142332686b4857532867043295704a9a2715896837125961040135985897464837065239706a24586137a621a998705104213859392078b447a56023947305a2a6553a69348819610421764a53679a7638442937506816375948148321a71020253684513801a4654095713659a754982673a984721003264846931b507186a309a51465948722748362972100353247926453476849765302651718438912a8796103025a57438705367b84453960a265181272417a05a98391034265694838104a16543079156a925979867287240a2104337638483947a8013061974a562527240a3a17896210435579244569386a07543097a66498751916728104a8510232365329578536a74429375061863781b146829a4710302536784a2486714785a162a3921756959842796540231032586a43689b481653a2369a4b79a469870547373051980121026493847b4657013507614a56280a72794ba2986210335,
  0x58a397610242b0413978653a92754862275803687910351475192a06834652866724a326518a834791499001325795a136048277b4274a72612684534751829890013356620a579183434b9152087a76696345022784a3487610321552a847916033b201687498a62574460525a9876845103312683943567bb461258a132954a69a5398705a47730649802110287a56487862a7454315679289145691459620803210387648b5036a74134016a574622795796a81240921503386382749647830a4236507965179a351694801a4871053226839365146780a50719a3636287a42409812549215037792940b376375043520947a59a818b3617898a46611032255744378186713a359641a754928938740292668213005795415278634463179ab4a91639877a80856050142326a39318446570135016a47562207aa7829998362140355398b7024436a782460a397865159a38914a17028510432686671955a863a396451285164a7380748307a9015422,
  0x9462251347562a526a1742631a490877a88693014305576847631728b4426795356348a909a987164201230560542a71938745324647306a2365289b78a824a9071053613a0516784924789435764572b328064a8571a895031023614a7210859369871174ba62969145342739887a46a0321052439178605a153b094867a728169468a242537986914303210572568835407458076a23246a075561473a96a219941021837583643658b438620753ba5796486518271479294a102103469876584537814a46279313281465807a96720120538026a4179356423635747b6039a5324809b41828a61021579876597863474621852351769362594198a07501420323a95710846638582675043b5906224356a87981191043275637a871394086513541a90656270a462893258210374579a1602843674a127546a86413243875997680132505a9136028477242671746a26845347518298960133503a480712569b7581640924365a639a0425a9734815103278,
  0x47a5756385376a46259b13869524807a2087690121431a3904765825b967786432945a41853a687569803724903210113450a927867563b4a528369a2432819a987589054674021103213a50867948641645349a262513817432a70079603218540521869a737569736a842796369840585714584a21020319510728643a58744a813057643619582587702921046345a83729061856207b139462a69734352185497607a8403218595462a6287514b48162a73374165a2a059349579078160120384698538257b94b65138a317ba546986053a74a28346720210918a432349856b57023a494265703618a928381704791021659468a36b835704317506484317605a582752982976210431735962371586438a647519412763aa55962988701024347369a236958473a54827069ba67598215641a7083a5498b102031958613975278216a5576213a3186524490867a8790210433241095a7689167465a3b53271b63a8652949871a892502104372834806768b075a232950674194b157b96213a685104293,
  0x3a1482079566725751469362547a6251398987801204346a35127809b12836079551473802ab3541764578046321624675b872164336751295236891074089087a014235476a8461895831765245932467a397518258076012043516804b827591748062a926740a55464837259968732103113489a3426b9648a7523132b947689549870567560a2802103182597439814271683561247931849528a67a6401203517a29793178653276923a1523416a980408a508570321462734a18590663436a85679042329085a184876271910423561a4302578987a758490167356389012a7469262140355674a7489346710535a190745628a29827a451821033634a28b86074a6874343297605185659877a90659ba102231587928b65367325523a976416253880707998064a0321412416378590a6748ba18735932476a4218598166974012035a564162834865a2347692a432a1890795879547860211034315a76980212675a84465732a8294163095108835a69032147,
  0x146230a578939546b802731a4721698347825919870660215432a531768409659335864920ba429a086576873957210234107a32698154567935a807146498650157a2678221034384a53107926546377256a7369294268a150849a887945021103504a8127396642936784769324235908153878716a1020452541368a0799745826a35764a2536278451976948011203825a1304796b92376504176346748b5692984759825a8011203105428796a346270b8359368754170253698493b9a6587b4b1a0214398a205761b319628057a67445a6364578243598799801120338a769654379b2a2186537419253768958a63958040104216783943970543785062324065a7865157a196a944810212356178874625a2183443625a1318562a87976a0995021043936204758a151638845b243a21793186a548569792a46021703429875627315495768a432251743b68a933984986576a0100218a967257952b84583146217ab65941695a8368079020341134280a659779826545871462176a9254135a89369087020341,
  0x8563a28267453138b6172a6741295350943517990a8760120484618395397244825a36731927546986057a860a3745280210918742a8407563260a847692750a341b94389716692810213563089751a42b43018259775665a9460527846897481032319586745157861043350791a662a28046794729821033565734374b64318573469710556252794986918a210023564783148671a5532674a368152408992598670142038374963b2875b246783a439167b2568457615809a40110235469278b567843143179563a8654998079040657a012123403a78516920b738a6027695486b032943503867781952413154a609872a84726472691316a891974359756850214039732378966258157614238236159740880a76a0123455697472569387264369a52a62543807959018078a0211437694375695a28647659313896425807020587a0121434715039268a8b5396b442759a639a84619875078657020121435342168a07927468532569a4965312a9458977648011203,
  0x967322684974783064932706a651a5314928071a941032853497897683401567456a97315287a284a99126421030556839483914671053941b05756258729a3248a4210376789424760396483b743297605a8535831a8606594a10227159186684253a6427425a31438296a089807677a4902115365128a703491852b7345462973493a15691068259467a032108469a81452b693867b291a265340a8463975809277458a02110356a2449806532865a4523790658a97186a74384927102031325a086749176b587583a326a74352169850a46a8904202117339286473b675926a47318259475b205698485aa236874a93011001042a8176953395648b2756a9743a554836a314687298a9271200016879517683424862713a1723496b96a33594498a85215021007965428487592a23516875362b7410936794a8a487a6950112038250a691374b0391527466537932645a327878865910420169a5477826934876135231b259748653549a94283786a021001645a379108229b0154837a76620a46532785687594103291,
  0x658a98743b431a86346971055629724a98621742100531452a7906383b69054872756a67a148593847986a950401212363576894343807652942503a7586a85931794976081042213784a3857644a27b6357964028651897641931a938102025471652083a960b81975322a483105b9a20850a9797357668364421759688640374385a672342907a55615aa7491609841021238175638674572618a4172a35396a541870685a992021043423601587a9716383a4674765921342b18a858969025402170335684723894576576824313521a7b996a4429a9b76502010813673a31724859476a23b51527b64395a6398449858a672021001379a46293b436851273a759462986059071208a47a468021153632530798432780b5329075a4695a1a76487181296105243267534605436a082727b9503aa58658713a2869749103241195a47698a76341146295a483b126a506725948730321087683542458965268473137a196b26a4b83b5423275a78011009a269389526432a586b326791549860585a7047918072a01b143,
  0x6573a374694318a6346971052598724a987621421005346719a4526893a685251a2b9360a8398705890277564b021143546233890b462385a45237906857a498617498562710203131a652094876b8258654349362145287a3b370687054a0921919415723680a547338613079640619526877a28421043578541630a2965427206a37604285a68574938a97581042318a9157640326538764761b625a432781898097013245825917a60346797481691a86534327589280760132453a420715689805b1674925369a638425487348a61510320704a823517963915b824676580a761b54399378964272a84321005b3a58673847b5457613823165749a6a789049204826a93021051894278470964360285a65270ab3597423897166a481023155a9316028477692684746146512784539897a00133259a4207318568b0316457276569658427598448a9701032313809745157a84163403a197663a54768097a2482103253658a38164465701473910a552589a249794873210326,
  0x2a18976035445310b6798286529b36a4785329865a9070341216a158407932b9317204586784564b9a3745298a68950701261310a8396547235607249b8b18672a546743455ba932a897862030116828309b55a2068343465972a6192157874a917806105243975685893574083263265a40961819343917a6a2851020475692a86579b524a873529740661793a43817916253102048305617a4928b47663745476a2325ba85718489596310230134918a26705857476514051a30586972487896221034359872b35789587620343427a9056192a164980a7561024136344307b55387406a3940657296128576792181a89105243785694605536ba872b92640a71857848739a0295631032416409a458540b7a8637651904282a59872335697210341a986745987438275613a765b49865970428041365a92a0121038579252b47974530a42a7906511498396837021a84103256587395439846710530a1594729874720832461a2103568572946805b683574432976059859877149306a46a102231,
  0x17a54926083695742846a12396941863258b7a72190314053a69518740282476475817412a2631a5893976689401230536159a8394b73546a841756205869097a438a9267084502123127351a890646735a27619641324327588680790132452516830749a6598b81b434565439a28a7b996078706450122319354012a67885173b46852761479289aa3798592063a456402bb0125a413687096543836a44b902365a0288577a789561023414a7523018696598675340591389a104757a28722103465396a41208767918257447316129845399867460312052453a706891679a69724865142234758649870013235610352a847978933754397a60651a86872061322104452a30581674954962478965723586418763a82151004232a50196473876595236674934856298787112a4100235945013876a2574863085472633584685719a670439102a21134a86079525b423706986a617595b14517398a798604014223451a230689753b27a84763a89634371580a980176012425,
  0x46358b549538a247591362845a8077040696780121232a54193870665493867442093385a02b85727a95381026412345a08617974655782673591426193826875a40142032a485360971988654961a435a698713427a698703014225245a1786093471692387a43967926543158b67a2840312055293147086a1423906b785635865a497529846a2897030341213a421065879879437626a6593484875239870a60502413143a5192780686726784b768943137452804a065a901251307521638a49638b350a64097a386a5948577270563192241972a47631a27644269356348a207808780164901235571a3420695858645a306b19481506858677227921034313620a57489759384865243a71398456a98756b70960402121320541a3679875b47564343692362908a85729875361020416873252047674036842395a65114983768a9a219741032057482a37586864577659454316a20943907880a65901223175a6367953865156712289513a807974a20698014243,
  0x34a576918229b3158674aa6234805482097687513104329854976a1032b2301647598560a8a644925837789561043213a205764981b6901528746950a6852427a93281695104337657275639527a1432179a3864125807a4985860124032a13590486779825a76986245147812372906a0134356253a789401704b132985849658a922950744816751033264063a781592250b1389764b209498527508468647a1a3321345a95498180567a0715642a974328396612705210438754016a892358693b6a8250a7486a352757a78960410234165a9240873179538346767139a32614887958420125064251a73908681575764832a672698453a267249031105915820a673487836a0397136015494878237925210546604a2981753973865056713605194587a42728a2104365614870a9328476471535276a963582174868490123052605741893a76875a3537a43a20689b4113765950210426854a1763809242b615827a175692369458b47a74683031205,
  0x13429650a78528721736a8a65317821439a498509034126234a79580617918b465231a5b9163584258a449773031206876237546571644265a31395618a807a8079950122435046382197a984346556b03a78395a0249b296845610237167942765478a326745996351480a2087809163014325a6528835967458b623276a095561473a924a18798410201358734865725364147219a636a4158980794a785690212036794694813276a5461932435a129807788a556012403186403a759264957a46472513a3156b899875968801a402120331698294831762a325964186315b259a42875604130767483835715418a31924764321859a29866974012305481396520a77693567b40a397658a9523248ba914287586421003175649617b5456736a49294365280853908780974a012231251687a9043748514492567a51384290792ba08681a760312357356497945266145952714ba8a0533a0984068ab67987021231635904271a89453168737a94435268a98758709a60562021413,
  0x3421a87506926a469731a3265428417396807801432594685271a03763658307914035169726878a2a42130454a651730928928257335094238640a8576497aa856103421821936750a46675a96734a268178419283809701432594a157860323657a647143265927918498807601432550a416389726b756a343b0769326a5088578a7295410324131a4285960776375a4065139390a5817574298221406324531a0687962667a4919651488347522498700133a55a413906728824617269268453475182060a790143357985678598651a532a761495162807728096a401234375479384581a532769139815620870766059a401422341286427591367826754a153816427a76894030312057645475685824765921329645a8079060a847901231356283658957612462793132914a5807a85947601240340235a81796586b5644b703a986a9542973862870510234126547872365847343196722631459a19486a08031205,
  0x4a25738109676923567a4196739628431548b7428a032105592a564427a6a46957236248510850788067490123134378593817965382674a971645324a1959a458086702201367585b63671485526714aa42596187978094a20123036728146972614a3241973a183564258978740603120593624714271856576412a83259a4073080874901236581734026a595754346910b96054812527887a962140336a52173098459487b3469723a5849685716872650a1042318614549653286b147a1532319546a98076a87547902120365043718a9278470a6a3275b4965083a45129685671042133465782141756823621479241695aa78367984012305978a4652678324a15342a96784a09a901580762378964021135a57814846a173472165a513642909a2b09890847603123546a897456187b54a3a25147605984089753376a9b068202123174139682867a434596714326958709598070852a6021413231508a796485758a47963a21432b9698756029b5a083034211,
  0x658835407456780a2324b6975561473aa789108964102213876b3609448760532372b940a865194514869577a8102213673785658674a1792613534815629842a50879014203a5760434237a8b63a409562b6a9384976192887045105321657451578a406345019a3662a2804367a99172821403571a3b8583ba7417569324182653980760290978560342418422657845374064b7960236511897a2a84906197b1033255a85378b467105379b60a156289247284a9459721303674649807ba687434329760568595987314a80659a21032217538729365715971632285b19a8070640a9568014423694345709356078a2a9274653614848738971902a610321579456715a7613443217a5386452a80792985860142033508698154810b403961572aa278786a26479942103353891275387464732568162751439259896467a504210338975425816b57634182937256416498a2967730231056257832715a45467921892514a079067809685014233,
  0x2350a617849697378244739639845624511263810027598253670a417b367524716493184962492758096a02185308652a714939754b64a435710b34086a175879821062352a316807947946356a7364b5465821274538a9370118208453a017629712b690543384a637216489a382751974602185098124a076537b854603216a4b3596935164291837085a014b27768983764512761834765932a42381a5939876015420403a271968589565364872a9507649b265084341a9101273367918a5368942843765ba72653129813a479a876014250215498706a373685915437a623a26179268135b8a978401425050a647821934b123607895b3618a2731279604525a1460478531597648326317485479631132645aa479872060321056894516507ba48b03156a4493247a69782127062130357a64b95157614363a195044ba58722436862589213007942b134716525269143283546a0980a98076870124357247631426a8b26497a563a824093087801946015235,
  0x40a8519762367823745a3629592653041788753a9610204103a259781644351b6789286b7a6570b3ab4949873485a3651020215970a6816375045b416a739736015a3423881986792104256a82783b57645670a323720946a86513a4178980391021458537939468587163a41675a33a5682487976a091502104235260184a7978956764a343615973459b288598a036140217024285766273b14947685a32251694b7a8953984987563a01002148957968741581364a23127456a8697374620890120359589671532835761479152632586499a640887014032859694735286534aa9547238236451040780980117622a5347180965752b76833620a7994865021a9176841042357203a1864955983463783497562526480a1987756410023137a6089224b397856342807a9527460348196795461052314938719728453665871342a432615789837669a02104560143827a5987613aa9067430a3198659726872210445256148073a9689483176237145a962453834682012075,
  0x964a83071528215b70346153b197384b97341a948807a0266250219385a6473514729b864571608ab276a8a232890474359b360516592173846543867a5197216534835983a790670120423787196463752153267a98461352a739a0868401420552384431b592b87634a51694732a3497916208601207558703a46375958316a04637905413a84724b688976211025836793758412a18735654216937645736aa9058012042376a24863874a21a362794521834a0478907805930121657a564231908267645b93260745b90a827311a8a6391052477429387464265157941ab49315ba0762a6098301238587a6568459547baa1567433864521987439709368021102746243658527b37a643298326541a34068097a0121852419760835a3798b8639362745a2561b4403894787a6201250136a218795045869734a825076469803557136879a210234151a027694838907685a0761448356a1539597862103429452810a763853b47863a9672b3864591704534995a87021102,
  0x62a53946587536a243529740661187a28193a37b8910204503942a615876345756b53a063908a746287a913210452435219a0786852946a78476023680a8577a119964310234564a178095235307637a561943058698749786152103423a2417605987461368496a738a687435204a087930211255718436902a47921806b365313a626b871359907987480241a56253976985454370a263520746a613a21a798980371024154761523980a795336483059140869726877a24621043543653b6987214138657b5926743a06a975a498705493802110237654194b85748765a236125493a03a839758690978460211026a2837105494b21057398617b7653653194a568098b7a031422a9587353768b49421863573495716286795846ba3294a0120015a168079342271460b93845736a94385a31798786a0160124259238507164a54b7608132a87365a1465934a8987790460123257594680b3a54073624325067a59389713189718a5410422636948894537432876356974028651a7471b8a16a39102025,
  0x673873964427815a91332814a98078966705a201234574a3925680154686a50713840159624867387952103421542a73068974967b326349635a38457190868a740211259610523847a7b84385b305a6861938607796312210445279851a6403467943058427b62605471867199a8a21023355a20861974374385472396573586412a971385910042604687a25139391b27845657ab7a43364952598968438a6722100013a0516287494678465834796238a0685771a31094a10232573192065a84615858477965186a7845316900a73903142227401a583696578543636795384658477189243100221789512340a6653967a4346a023409a85787117964810232556432701a89469271a5576a6a944385710880547301232624a3590817675936a31765464893714820489067a0123259368207a54185b7601432b6a4a97346439158878760a9012325792960b535340782b3795206461184b531a789837a1052467253a9658574063a2352974066138a248197316879102045,
  0x1843960752a29857604b3b137126a544713a2908887690342154320a1587967659568a47430a65832654a328797381004214963638914715842956528614a070796078a420123359028573614a74585644a579b2940a3a789667908521023319605718243a65422a78357434209a61586767a50891042314261a80759363288317437145562483994768a601a205435820a69718781640639a3601549487823736521054256a86719575641537a9246153a803070b9874601432236192407a5897a13505a7930856415872869742210436842a67583467a25267434216598070780a49160123352096418753a6b85264a624332a480917884770a962105351970512346a8573246583465368094a857879ba9046102321519827064a347897a54a736194243857a0880931601262535149786a026b210784594b2837593a4258738607a9540326111a9584603724785b096236b585464a9372941897780a60213151359862740a27b586034965ab644852374921a9708786012315,
  0x6a50213874958768b0533460a9253296a48a879756103421256a970183475437a653741923826541846968701320559675416784a72341954821653597a408a0782012336563478153576563147b32685410708970a698a014232732989483614516a753164972a348a7897305640122055364792856944375616219753bb5384747a3890a86011202204a16795385b43372290753452986857716216049104a3a36294087a515694b5845469331a4b289087987637065a0213125a60421789364875347359398456297817362141060255938581587633674a92423856a80704901a7450123264639671934815239a46346198280707807654a0123253605127948a86294a5495a29a240638571785709141023362754108639a496548697262853947582387070a6403251154a218076938741a27b293645ba4723589060684702131527a51980463795b84467282634137452870a08a690123155698564768135937a21942183548a8a2700597012346,
  0x6356454a783242357a13698425a0709a071598014236534873946b58563a9243a21496807782a7061a0142357593785612861453375612442359a67a6980780130422a98634381568762143a52736941959838467720421056758961275a6765143a54381698030708a795401423265341659548a39637a24315496a047898077098650213128935713584765867142a473261596934784693802210579326327186a74621532638a4150808706a7490143254968879467525671423342a59680707a068a140123358134a265907b354540967a30815692887639815214032839a267045172a4167a2b82653948197a0970863803421587105236a947b65a8376054a9158627379864132150422750143698a58b84a6470293829a6485717269701310423584192307a56b7762a7265454816b2a3289739183140059a76528140364364830591403815a726877a296213045654824781a8641537351624923546a85968079013072,
  0x823a14796053219b05476476a76a15965283432754819010283362895678254421657382935764a5834a7849371690110209786541572486a467a139843169507306908740123254852457862684a5637429482519b0709907815012336576a465794a158579463136281458070708364012329402a37165898b7656454670a3462095879a19837511023244a38206795187627372169a6543291a543889876503214036a217809454576357a8629044965083578471391a102326345917260a849256750346a92325046b8571813a961023473a241086975576b76847a5965839143752889062a02113435a48791062149208675b4687736583211754398b06a503214961a3809274542b1709358568759b66492437529867ba40211305734893680b756847a503a270593448145a318969710212675a91028643862678a6327914861252759389001375463a201758948b524197036a72746864039938475861032513976475312731645a95134a62a4948786680739012205,
  0x2451306a7985481567b719668254342715a8a764903132095a12764308134802b765a6845768253941795387a96103142084531726a091b52079634782a14a3689249538758417503216048a92715603b653072981a5749b47624848715986596a03132065a978823795b138165b279741ba366054349570942630120a878693925872358761397164584125a65a99748041023541637920a86b791b857a2379645a421583596864704102352413a86079374a66257314326587a91846807014325975412068a3672a6672491865139934758987001324532a0879615402971b4685b590662583a402593607118432795a1380672484724a8726126845347518207990133653542071a869b95416708243665634b08258973591a10324752a91876034697876a765162418343275808a90134259826573104a65031b84727356a074583297ba86945103261920a876145336b015278464a79a2436829453728751030613a281405697956867184536417995243182a95460017283,
  0x23a617985044976467a5b5069492508357713a9148102362932186045a778432b5a765736a4236958a7038695298101210450a619247387642365a442365385042a857a971893102016695844387594285607337602b4a58613a57a3807961021425742365384702342708ab42705a3995a97869186651023149a123486057365127b804b178024657428a9458617a9605321373a865396785248123745a15426973a46425691097020318647a541a734865562713494615837088a759960123205a8629345b757843643297605638a17a861a7359911022407628681523756a57213a42836a4180749685790142306758476934216a57a4931369814580708679a40123253024571a896965756434605799628ba348a138450110232712a3905678446757a7954616125484281538a69790313205063172a498732663ab2379a4245806985718a0175104236246517390a874366750345a92328096a85712985711023465a413027689674113649a53684932471825a6980a032175,
  0x2851a67940318b593a6b467931583264a0187598a6475032102937204156a8721866a741a3b94418956387586594073a03210213950724a86b7569654273675243829ab9875a9360831021104824365478933a605742532760a4468a928865a09511021374651b1394685172854a33561972aa64849753206980230177a697365786a53127516935a361499804098758ba032142828376b537462846219a332a645980795867510132047a69323798651385642aa1625793589b58837107a604201449a8376b7854512847a39531764a481a72652b950902301672a18465093b586a43b27543615a386499704098776a50321125798865573146a42a9673368495280775298610123046a521390784458347647269033685049857756198a103212758a2b2654843ba06254a07638651749a6908524391032174798856417a854537142a42851a307693279850123067843a84179a76437365a24423685193859508a297012106759487169572a843619753658b41807908356a012342,
  0x52409a361879454a8a925376329486512877651102043586776382578414267935235469880900a796501123423a07159846534285a943602538659a428a617928310401734182a0965745367804759369034165746825982101324a30519687253983724674695a234569189687517a10024328a0915634757987426563973294865128a7681100243652789938654723b72486aa249670554849613587910021356a34189702b7132069484755645a9285746960780132132a468359701351b98607467269958275784658013432402a38165973102b759864b1782a6576523458764193142024a30718695605317b948a8364524269285753a721103046785a9460553867a24b92a403614685741609295a8310321718465683167435a54671399832541a874598906a70321022a746435029368ab4432976051982587190374685310621a1569a8b976765a85a9673441823658074753a8941032102a7598649527234a54627a143851299803b35a8664021107,
  0x81957857b6716b38457321493456821086b729aa50214038214075a36931954476a5562974a3168592878a7826010214038547694618247826153532647918a598793976501302435987346819432a7658297513469575094816740120233895435719824137586492753619a876486250701402354a91207368732b1609845657986135776450a01242376976835438a61962714b438159a70769055980142327934866581733a4875615137460a94884612a5995721003265321a70849b5637a4542607a48695037795198816104232743975648583764675a933426851793096a8450121028a2014563797946b360847965386549279a172a8411020536574218a903412b3097857254935a5417266780126347a898b56457316a2467532132681457095a968012043705612349a89824487654697302382a0497567186a102513487462b563274142a7639238496580900592680151378569743408517660b748a5a9307654982246532211038,
  0x79078541634a718605930764515a6958623a7982103247635853864342658a7429375068611a7147924910025378a5894633246805767302a4545983a49768710639105212471853512864136874a5623957418a784a653709960230129725a1b76815836a2462451379a804508767198025a9603214315a489461978a645274539716286058791097283a56a303210478416575862934b582432697519580694806a237aa79402110397165714934a536563274114563b88798860a54a9032102623a8389047346a724523790668957299475815a6410201397640a315286415b8a431453721958a63852608a796090321747589b270846238650a46970452a8b557296481976910231367538536847653b2704247a90534a127a184896596100312165a8729043349b08762545a76931458237598a9b0874012316341a268905715b920678467226945174517460a9805321341697a32b7945b6a7438473926513980689ab856745a30210124a925370861528b916703b1376408243695a782697895053214,
  0x9837678b25938563a421142569ba435939087862075a60210144673785965a3720489240637546319546188370aa91052122a7394605b37860a247260a5385219891357a94784103216935687872b633567a4211425673949a5390888960725a02101465238a957847186a323492715698605352b708634a997012104a483558972434058a426750a3651798913862a0649103217547928354b757803643297605938aa9689073a6158102214935476726b53357a4b69472135985a434818a66a70998021102568247450b8837a4245237906a36529a896794815710201384a213076956b1937b72586b471299a0488902204618b47b0515aa18597a712b58458671231425a73b8659801760924b9a6023034485732238916748471b5236512739a9405a99657a488101320658784591407513869301764558028a462476a792103236742998253546a7862354907534a17478119285100236257b3854126257164a8942716536a78069385790130245247a2574164327165864917523899806836597013024,
  0x924513a7608532463a75a573624683857b8192614910420a245917360a8793567503460923256b857181ba297610a34487a51064923973656a14765628937854280985a0401231756a8447890658630742374b562a613a58210799758102413468931523178491847635a39124567675975693084020a1254a037681922b3819460737645259842507983a72110534636504a279815748543279364386428791681576100253965a103472867557a22963462872853480705901341645a637210987b0916852368b9652254728051a947710334602798a6514354673298b10b4681a373ab1259685740596871a43028a565793b8416a782b37259164986053089b607254a97021143a74836954748367a523425976198605a573603291ba9401210883795145b7328425a33a2591649860570496a0964288a021137768985679431584621731a7249653ba40147a5988560a02103235647293572465827a434267153b085a94a7a38690861011209286a5709431614809537b752459ba28567243682068a7034119,
  0x3a18092746593687197065a03159673226598782104341523a689704b9275431a6497569216548b86524879032103956234170a827362374a4a257a638945579865894610031215420a78396257838a461716393865475619950a047a80432122a0817354968645670525697442a69271958a701a810423335720916a486458767421b23944586a8758a07a99520602311362a43180579542767a38750932680595a91a276186104234435210a879676528a41643a56a3475328069904850321175128a790643432b086179573a65a194137425a57982080243168642a750391946254173b365a753684780980a739584a012216324057618a956426758a350b724865a7819217069410423313a9742068579506b28431645224b7146ba129907065b8970851aa764129b538456a13b269127a535910248a3988907657603210437186448592b68a5324326975159307b85a64230948a6021107547a609435278b43265a8715936869511ab397988b63744a1200024a0217685935679b3806427a54653857a9178a6441102302,
  0x53a21790684486547a4320639860458578a7163919103252736a8159237836a852432765805a6970b4084562a499702111386a324250984803652537a68651a173697150a278910324476a847893784615634a4826539079009568574012312847096343257b853b764a763956a8091192a74981385a65b120042732992768375465637224869518070069a85a401421357484863945786576a336284518070907a649501231280a2371645976425645462bb6a4503a9819837857110230a3874201569ab6078947a5315a46329a8398759748a5b640321601263a401987255734846a5b5736238625914987687aa90402110383a1409275663a8677605338659048974a375a821401230967a18524b7876433427a49503828591769389511042063569a7024815738644051a34a510675866793982140325432a76809192468572832691783165a47983575a60314024698675315732a43659328a46580709905286301217431495807a267976543056746315089224a98756214013,
  0x43081725a96b62567502574243a06b57169a178948104323462137059a863958b5873ba43967586394ab9782756a410402110212a347695086284b5376447165125ba867891452790312035862352b04846750a24a6759a5687311409621a7841032395874642681764525297a46153288078070a9a6495023113973469521784a52514a54361898037a62058960142371259043678a7864974563b37462a358875805a969b104031212934510687a276485a27591964ba7825340739058102431656a878435b4756013064a956297458202687a942103133892649057853670b432765a63151a776a19a4598310220465387718544756a36a42543862107980a9a5476090122136935671933678a74b29235984650800a2a516401423758760234a917642953a4625318953a2987507a68087b60321142541709638a85b697ba463b254326988904680574a175012913470531a6928b875685025a424b8a69187775109a46104233431a86970522b15908763467aa536287214398a870691012354,
  0x475163994b85633586271574a016a3843a295798719806ab0214022a349751068b58407963172a662a359187523860a85970342141439208675a508367249b60845976b153480a9398ab54763271102746293479853265a86429a7535a4159a38180662341020178573132649762a4546732a31984624908ba539685021107531904a6728386427a65672394321546b4987a8597a050121034328938176b681753217956349a9756483567080124026129a2378518756532964184615a37995886470413024a051327689957863b475693238904268578761a5310201462784416794235797a15628192645798564980032103734954817653a2731257492469583a76958861013402549a858694a4685747560321869731183697a451003226432a715908b53476815a5164974938635849982a737a16b2100026458a4807696358475706a48493751a199138a75061022326753871b59678a335a46512436a079800a816957404321298a4756285a46146152263814507007895769a014233,
  0x984376250a147182364a2196751982456856984a97032103931856347695542678627b453ab4178385369907a40211022587376b8240a8553b7609a81468751a41569907a4103232578a25b86974605347a05261a68873116907345ab91022342174a495787a55a94631468a359807075a63086940312124a08517962367385873694524305a98718a9215a0410432656421b4848a5254726a9126598a9807078930743503211665a84713684a5365a7425438621089a809074765901221354729852154a3621a94246815908777a590668014233354a172609857246023657a248096585717a1a894610432354721a80963879251362a8546a972543809077685012314126947785342358b1496b532986058509a047a37829a403211648316967954338127512475936b8479a63865107a802140286274a47863923176b394126755865a483a95397080114027839541472a3367149a84391650570690884760123527924a858734b8a574397652135b96098741460a658a09012213,
  0x50a31476829323576472946426059a571689a37501104238605a3721498496375279304b4509868251867167ba10542324061a35798b37863545762392058a85761976a901104234527a66377318652576a321328549a4908ba7369850121048524013976a97647a2857a6349386259149876852a5040211038a45137a15644627a95a3651499588098730670142324659691578a34359762326549880709702a8650123144618359538711247635a39124576a64879756930890240122a30917684587426849756398456218776532191040237a514839062856216a23425638278159896704015347967463090671a439014675842aa54872962518721053341756a7264594752a365914a3289b3928863a90708576021104568a43479831237654531247966897884536a907b501210272168464597386ab1239a746a549898705400b378695a031212759867b29a6157619a4283614a07498520857601432372169452964a56116375429216854597848a07031203,
  0x5243679572434356721326945880709709a8450132162754a8687958176a234593176269b943a283a056907850121049a58285075780a334207b6a8146751a6416359b47810232981247876426873174216531635482557a964080321093486793796247168536a924531b487858536a907a401210275897918573a5631a42a42615892390a6805640143279746695351a457914622465a81807002a678590143235392a6704816378a574623ba1839546805307598a7469091212142a3798056b49625b39563a43b58627a05046279a4710231181a234798056465285b4963754152b186a7867492a90321033498a6759330b687a5449276583ab5491254a798637108b62100128765295b8b2a574349162ba7596020a3759740831849a0132164573a83269386542543791268a69498705620093b518a0214179023471658a58564746b9a3562804919b1983705761042321398402a756877a7a16236953a1187532806598090342143a7524186097b84435168a16b5382436398756a9759a41a7210002,
  0x697443789657126b43a29347516398a845168907a502310285a6b35674831b46a37518325460a8907598967040312128a94697840765150416a97362978a72826145042150336783875944370656790543aa9535149146986801a71032226917852336742962a137435286a0a75047a995406023118a7838517683752641273164956ab804649789530132027689b593b56843a149126a355806a07428398a90752760312146354157216a4467519aa4398560390690887750142327a2b4672847036a2365a0478651159482a910675891043232686739b276a57361a24258693070990785185014234948a643627b53528674754a91a69130817548398a13b675912000286621933785a93a647158916327280836507a90154246987694487a6546193a39265488070905385710142327647653465785a31794382654980709906a8510142326a9986734423806b735702a46586138aa919537805104212734467b27328641576239a31854294908ba53a785021106,
  0x4a69520713857b936843750140518632773a24521046987321095a644956684a79a56584314375288762790211301435a760829b48902673586a17a6913421745b38897060321455a3980724613b21760894874596a2643a437529889607021135305a9182764519462807b64831ab2737ab94022b605815a901485a5434621875a31876b519764a38625a192795680120437528676481531876249216572196548a3a975901204334a68925701546531768a469157331a2849927968501204356a4697213714a57614322438a6580780897690142352a39415708668573314787a29651236154aa578629012043016852a974374b935643750140961a5277825a82104634a50137268965732670832a642b58946857a1a095210471385751276893612a7573915622864351487896001204365287761853a18672512736923849514875960012043341a586970287631268752754369931265847a58190120435143a96270832679354a6917a362281965a4585819012043,
  0x75354781328167a2b97263a5385246a4713985984021006754624893687561a45639a4734685212792987a8501100331a496725086548324a677b394251a569825438a68a39021071981320576a47680b374b5b6a59479480561458236a97221108396a788475093652478063253b46a949a98760275541013215482963761782453456a73823749652aa98ba936b857402100137684951327684ba4865374291537696295975380a010421284651982723a864542673139821468096075501497397683792586a547224365975284631792056a8011403503a7619842792b387a44927056b450398156987561043213a0521976844568863755476392432b80a19815694100327312057a64895b9147860248032ab76567b45978658049a133219273468538965072543208672ba9730648958751a910132476a3882574576a32b43516a23628459980798359602141015a903276848b9538276a493652736514b298757a683902141024a590678318679a8726593691342184725879a06032145,
  0x72a10695843391b87435637529435a9828589260b067a02117476541a2089384368b07a3760423659a874138576921042513452170869ab18205794665289b7464a348578762a0950321318a1932547063b419260755456a6519828767980132439a53162078432b74860516746a65a9587825790132438024a7159635690137b42ba836247197a5502b49b8971048108b5a7853942793785a3425a394273921854486986675a02100164510a29378587438765b4371ab9368a524579936462a0218014756513987646281743a2a7346959b354865a209870130212843761472653a367514282916a497580567890142037928369638b242387a612571634a5a84835697097501102435064721a982963ba492a6753539048283a8675706105241562a7654928157765413243268a18570939876012304769568539527b447359263956481807906287a012143564a19380726493758346270a43805295717a6956810234134a081276596485375089657442358961a3896a132102047,
  0x879345648734726538a3497650286511a831a959461022707a368443921758324851a7596724315872a695602104381495536847b8457a6341a39756563273262798201410657832493756883a746256542a397145187863410921046798675468374025354076a2154812b69798380a9105231745698429786416875233a91b45286552938760a790a4021031179466b8175236a46a57918294135078060738a920321544398765273b4652a4783394276054a81a698567592120031382975813793521468a2a496531a472965876850120432457a279864346705476a50326515b818209871a69103243587a696384765385637a29421586378a4097a492503210195843645828a47b743915a4352961058070266a89021137752a82679358a157a1432243615876079698540142031395a0746826284756a765a32142189a358870a3979650321047942843608b8267a345237906a569817a476958524102031673108a245914598a6384b5a6742856a35094793680a2032171,
  0x9a4b87094037a186a3015947962558226a681532103743685429217852547683a61324759b4479756a3089601302172695827614a36154823946752156587280897a0130433427599735824128753a24a153678a695699673804014021563728742338576442937506165a195623a78891002416495473287682534297618254639028009767801145376869478025832576043276045a592a5181a399687102143976a59875342743506a5327490664854161982897b1001233728416a5091598074b62ba5334a1463a3597809885740271266808716954436857a1a09716458525472406a89210323589649725854827603653a479214a1397646587100321867587263947285a316974259365a82a04958967402130187a638759643756ba79563413864152520a39988701102434a1589706265413b6827462579389a2536904785984a0213014a3258796013657976432b49576a3984156820ba587940110239105478236ab3876014256a245870375a49b42388b366997120a51,
  0x47656427819b37a628549a754632513529198a908076a021043832679473586234a675195a641235a749229689050a7401103803617a5948259823b1647a647052a426a3539884b7398765b0210147a95012683715966542a3b962142b580798760587a94023431340652a718964b8356b365914081527797025a42104362a5018374696948625833970424586857a167a09521042312638105a97498677a487452624a48752380a66059032131764a847921651768452341235ab95630a958867a2891702103463452754268b1b42a8653a256194a881703278706951a0990433a189725406b921076845465257a469487523896a09870321317568296287b9415846a1b39731456a843495a9a087527012306283a146970574930158b6a45ba697651478452987268a0323106095384664018735396541a7592703827a951682130246a034367484b08a53475960156279a82994568721012356424716598356841725347b96a89987280614501302369872457652438243967132845690480079678012153,
  0x8a0126347955104369b72160b447b9b6481090b229878a1628a55a4a382756091b1690257387152a5432b1845738967809a0324164a7623018596598756340691389510475278a722103464723106985a897216b479466215484857238a567903231054a6871903223810b7496b3587b321549495723805a4706261881543a9270636472536a79127628193654885a581901230495301428a767625428a7546986542576317934810023146291a358077653783a44356a62a5875491976894210203127301a84965673b460a34670935964857813927a48102521453a2716809698b07235141822467659348753a95a8740312609253801a476465278103b516779a1648a437a958908540a22367a0216549835426760352b6a44395a579418727869102301431a20589677635684a75a2685337415889010679021324386417a059214b20689574b6aa565183857498971a6030213249541802a37665327b8041b82736a22a374159890875930a156424a016798354586582725647438658727913694100321,
  0x406123a79586876144037b0984a35857265692a21031482501a364795367484376926948358757815264103021259647a08319b476a836254923854aa7518915667210420337902a684515738644051a349618598b727039221403641a937285065963a6843b40361523a58452897987ba964a2210071598628453b663a754432765153814796890983a47a1022012816397504a86475334b62547269b259854b937aa98280670113013145a796246a57274526532694808398008677a5902143124615a79803637483157a41529328a59677962681501230456946872937a6157312249613a807805a6978501424373412a9508636849714655179a46325a89385276170123045478687355764a4236134586298070870a29460121533a215084769156986b4254ab436258a80798770529a640231313a015826479764873843614095836276870592a21045323561490a787369857263642a8954385791b32685a1042015821306a49749627654796285434957288805076a032131,
  0x410a238695780a7867654106b1893758275392a21043474a5123860962653a74250b49608237578197896541042317826857645487a674594238651070a690295480121332834176095a95436027b6599652038ab4198a187761045235742785b65467a4a69536284518070703994680121232450138679a467b6350847338254a6857719658934102201754190683a25498267a76936825494a713551b4860312703a5480217965682361459642a23985617775893012304429a805637135b1729608586a7b69423745298806a7950123147a31208659489627641714965483a43715886b5a70122303a5497186021b2806457928677365913a27534188a69503124020745a6183998375a442935392508697a648a537621042017a23765392765a5631243256a88780089591760123443249506817a756856759361483238974180a76509021324597279481583a43657a4286539807097026865012143863420579a16b97834a7961853237415889030576021624,
  0x28738b1847625921736328514a07406960587901425349865ab39576a58642536a2497608409a87a45823709b0113214269596b78457136231a246592a5388758a1076012403541876439682382765127645a3a5873486532a9079021401652931397647651537164932145687a98287a501230436278489768721a59176422634581a39578659012304351a49620789867821a53a96422634581a385776590123046195478b739654625137a9640943b9a4708870853625a0221b18a743628944a2471652a53249a80879800675b5960231315746671953a45731462245863180786928079a0142536591a402837754928413762a423695880759a65867094012a131673205489ab67481456962914817845389060a5203231796a24540839346a255720a64349863b2387758597a1020112a4310678958479567196526215484857238b764a032310395823679157126263157981243654775889600123042845a3697017657621a513267a981436248859587901b304,
  0x231978467354238ab3971265459872a6858729604110369768454715a56271944238651079859a80672014233341856392784168745a51967425694a19a563a0897021203582996548482572a496423865107087905647a0123136745871537643721546468513208a0670998a5014223204637185a976564b27609a842b903745a9368578210423176454b59857a47659a13a8645980709032847601221360437218a5975b4546a7693562480a948a938765721023014a315096782562774526741a94329568a78561301230434a2105896798757a79536853413745288062a609012314648978394147610354017a6963a20578225a678210534475210a689381726a79236161453828594786a905031247a46748532a164736921945163a05880086277901524324687a897635342876951346274a2789a625919804011503352847609a11b48056729675369153a1a73928278850603491415940327a8638467a73417563a38561a2987564098154021290,
  0x283a905614786465735672491423158687a92850142035a7180369427646187562143a34a58269775985014203765891274185762532164a26345a19395687980123047396a4649538a64572536a2497a049095a78058237b6801132194756393714657216942468931807850a876a20145235869a6598a52653691a74236851a973978708042b012314735102846a91b84a58ba379448a6352875796590602730342117a9652814039b35843056140351b92776792a8521304602a51367948626087337604293048a057a1529a95618342125a019847637b736044267538254b68576415a99821032010416a8275935763813057643a810559a296782a21304494685758237b14786532931247a6684259659710890240138763983127651436782372946ab9a549658718501402338671648362158a231a679589236148a57795001230468157785436463a7853a74961968a85242745292011305386243187542763a127953649a675969852378042101,
  0x983146348156352768b4596247314879756a985022103583947425176247a856167394125a58697682930231043789453127491543672aa9274536854296569108a70280136757947283b696741a3823964505a06908718201523447255618726a4675392923854605306908a9870123144617353b874117436582531246a786a5995a7608940220134285163846281475a35279641a28477965895060132038a3240675916bb7726a596819a317583289050876034214865a1320794568543a469024b86029577a197385681042319418205637a83735860a5943a5901529978676221403461a3520974884683a379014091685277a5626a92150432a301976584764b605425a9382546a857a7913819210420356948456837642750a332904765a8173a317968952100214571934932781381a74251243579665aa96895628070240136754996354a8736472135a3895462980736a754980212109a205817346524697364a549258631a72389578104201,
  0x35a09614872746546703425b9583692413aa8709681023150172a38596423b417659858b40a637a4945687368751a013220819715237489a218675437694521895a94567208a602301346511249768337186425532149a686a59a5372980402301746956198a40618359731504658320b78229677a21503484354673883765142952173a46a498738075159012206a879b832815a4659137836a921758007a256690142348943756567a43796425428563107a80056279801421389583257604348b602a5b4907a646959269737815810421345243985676125784339b2167a54a93758769a086904201230154a4b0789b3a84743297605a5611a9861a80739562103224658b47968a524541a632465238a80707a897306950342117663128387a157a1469245863a8078697209540154236a85679573a842657313489526807067092845014213429436792765348731a4623182594859578710013206463975528746128a6754931745628a8794562108a9023013,
  0x7463a02158998685734091759856401247693a6214023862796854a63174834a762148251635780759a014023839637685268573494276538356421570a798a01142020435a1789658462a78b329067594865021a5063941742137a092135684846256b787462593325a8061a9721951004739345a26087186b1432705b4215706a53868577401246324390716a581b3745980668203b7a57454a85367191024233826079a2463798565428073937a460248a9915746105213659a21308743b84921705a6b817042635959865780421636479541573b86a92751a64621a350839689572012340876a6713842a7657614a932896418078a30952012345602a19745835b92574b4376a9582043694a218807510231664521970a8349b56a738497263a58649857712504a102316576954157386ba92714a6462a153837868975201234054794879347a685764932382164580729b081a01236570453a1682929b6265576ba92263908a1784877043104315,
  0x3a91546780245716283743a72465a8569237490a59a6802103156749896547832a47159633694581980700687a45012132453a092876159686b47417265a36b54899875a098a03202113465a91567b37a645417932a3982456980785207698021134281640a59377b63265b7632549315b48a08a5868a9032091174251309a6487658b34ab467952a28541699875a08709640131323824a0569718169b47a5246157a93129568858a642034021037521470a8396b16878356b562943a13865a2a439172085021074263540a7981b863987253965174223964a837587590a60110246574967498875b47416b535384621093a89378a56012102453a0782691675b28464216a5736b542898759079803a0121341542083796a5673b4ba867692334156a89875387045490221015a6247108399842687563347a553846919087963b57a401210272986647508928260b753273690454398b1185a6a710132462948749865326570a44320a679518619a78a7053210243175a419826032b58360491314607b8a9476b973215a786013524,
  0x6349585497b33847652161327a450a89953787809664a0211026747953342756a9356421268539485800a3698014172742a3769473a654625a732456381898009387601145282a059617432747a5673260592835694811679858a1040323a70145982667455736242963236458a879a21784910053162879595437682a4325876b729450a43899661587410023129835432769426175a3971563248565397869780410129367a2b789256382756341241357ba4568a356a7980890101244561657b823426a785972364a8654239477a8a05902103158982634573a14243a692534285969807a708573a024161678387924765321a692743812645b793585a08a960211048659494857a462146291532b6548a980787507a960131327946a57064984620573324957069248751165b8a8b103132517964256937a2851761a92351863428406747b5a02103869847725b337865a25672431435a92609839786a50211047a6535827637614b22639745435b8619a708583a9011024,
  0x3a2498861742472a618324765931655a8b87590a670130245478318375432a164754972563188a3689560790120423568953478b82316457256913743a7988705a160120424856a7937648481367053a915476b5a51367a9289321002497632953571234b4375921325649a878a6b0a6758012104945806327a1546385b7472963a31b6459850a8a96803202117452469354927386544293750661a5138682877a3100241783969745840658a350697415628a3283a560972101245694a495783432b673569740286517a831718a635910202478a646784bb7638a41659353846214790853ba7950121023a580419627645927b44392a6132ab45985098573803a01217674625019a8386b49753a83492583546917aa867036547012102794086753105a7618337951604586938346a97521024229768647598367450a4725a69359281593468471003213678a567b2513945832ab79147635a83098a7085966420120414a89896574314132675a3a4956270a6573588a8076934021102,
  0x58a64647253854706325326940a349b8131887a957100126690855714380167a47395a0152249862577a9862103346843a47356247520623a9504786519851697317a9810032436a58587697a523437a695361458287904869734a0221013572906a4817b6387424629a53b15693a589873702659021104327904a658125469ba74659123283465a859a3067098401317232a4018695765489475b3329463852691859063a70a8202117475a62389547542786032740a3964a95986a75068421021317865a683592378620a4542379069485399a754687310012135a14287609b581460972a672919a357a713585840134265a482179306b321406978645675a174567385901243280547153b83765a15061743a84257920868a9672130245692b49756382316457596a13743a3858706918012042a394678953780654245270a635186138397865b07a10422176895632573812a43b29563629584878a460a57390241013770158648375a015071634a869254328a68795210324,
  0x9425187630a3647015b825b7a837a496ab98543498697653120021354a1268079648573a466759243958579a182a76131023043059162a78475288347a47602328a5857a519606931023415461a8097237309637a7a1543058698469876152103425306172a4899b26486754576232a54857a679114a3102308478a25965372648934685a7215467923a9a89303b84750206113a50721684976525426a3497386421843659783100251472569973864b2b581472a314926a55690869057a78340120314687a224b7593187162543a32594673568538909607a80101242a865384072432758062940675353a8416185a969410312775a4350b845860327b240a97365898719161859a641042325934287b58b370a422570946a56a91781689685017102334a65387490854a658703253b706456481817679a4a9103122a473647813527658143534976a19958380b5947016022a53378b6476a5827625341815649a059800872697021134564937b55624a3843695212a3516487894790786a013102,
  0x9638520147a576378709153456a019462386592210347672a76843832753674242586315a7a80398096012154345012a798685727803542a3695a28857a1763641910230485a2631955246a3251694a682178409678059301234780261a74953562756457396a42803b87986198705a102341421a53709866759338467b62598439625a7497058841a01130284a0139765247635638b425693825496879a817a54100321405683271a96765319406709314587258659874210432061984753a245197328b6b837364a658042a459a2687959720103138a417659022598230766275985063543918a86a741043212430197a8564639326a69475485627988152314100237240317a6589b748380a5497624b98a5765176a094310232173a8169504245384a786429053506985771b3a694a102321476318a290502b37168596ab49037908a44b8a36907874361255211a432780695567488b356a6537514ab79049460387b9a031122653a1074982b25471930876a6954738b6458a934986a7b53120021,
  0x76102a854394807510567a3698145587976238621043234081a279565642327a564a6345294857619873100231742a73569256415a17646851a307a967208985012334965267485728a656a93349156a8045a38047190123273508296714a54867b362364b4590a33962a7880975104521564088395b381564450761526247a6748718a392100326537a765393576b594a124381569083870076a9840114223192a068475589ba248175a34159836805b369977601a021324179a5364802957684385a47a3636125498780aa56794302120135a140628971647b8a763561799358642a3178389505a0212048a3240716596734b274b3b46a5965843187a39885907601120232164705a8954968735a46a7243985a980580976674130113228092a4165376273a567256a39650841458a792873910420154923917b6274852791496182307788a35056a0123645986691384615a527a33859621807780a274590123648029167453a7629564543a64a2508b9a3761988475102301,
  0x761a589430238159415435967a36b25488110a86a69430272073a4680527911746846556a19731389542a3778398506a02120453879876591316a42492167356a3478a79230680125047a246532674b4381762417635969a5829385b30a870112048437643175b2176839412673a655396989570480124027983549372a6a679432483152a705a6098861701235464796953146a572916332b1a48807887a509620123546580347b35350768b039756a984872842511a79210436382a73b6871472165613957422a4589675830690123044796b8952a619671a23345816287409638055a0123477684a564734825793641a5843a56172b9705898690113029a1473208655731768239574268632951549810a769a802130425a49067183384694263792b4553268a1a788695a50720113049578476958624a3496721235846997807083640113525209a318674924637a74265398260345137a59878610402156383917646751936a5582146377a850a09894014322,
  0x5836792697485416b393725461a34473987569085a0112022641905a387387494517352a528469302a8987629b0450137162876343279584375242156a3765a53a9881798604110291a58026734708a7b39451068a149523776958621043257834634285b5317ba129364a7a94478657699085302120174a2765495187325a91463915a0500987867630123244a53196078276298056294a429650857a51738a9461023312540169a7386b497a32607534586a2857218a5904610423198735872375a1963245a51896a3704898006763590211248507374945087a304a195756227b49826549a1821033694a27572064246573624790b593a8751318566a4891030121936593256568414371592315694a8787a69a70830212046584995283371b656a94314318652a7880377695a02120475632286934718a32674a98652341b573908a87560112046a3755783b3563a5746124361a9980486907945a801172263a250984718b37564962357813954b709a863a576098021124,
  0x67986515718a379516242895360a700623879501243490234a781567256494657a35624098a812183a6057104239546a17309288367035459a232865098578169aa71610423489341897137854a96371a23a524615789782660950213043672a42528a756337524a69365842a579607898190113044261a870593547318a6321945a8356942529960687817012304632758636817254325691843915a57986079840143022a60197854375532764a35902328649a87761659181030244a301627985694738496a7398456275982517641030216a8925417363785413725916a94985360a77534012208372a64165795836a137915642549836795a087301220424a83943895638645a35126497657a8765971a803401120245a3089712665a4b287270169b46594898534273a67385a931200162a59b657984285766215a9471385743a78a3123021406738a475836465b7353a749616a29259731484520112012a89513b96326785597164326a884336792a17052104,
  0x7a327982a541372169a54821a908795638074501423684617534751627618534b23749a165a590890883a647903210285a359576834179324a64159632a0930a8987605702112471369956561243a436a5913158a428787a93670850212046143a8595732b41165a3924319a567a38097876580212048451097263a5b9782426719b2354968987584a03a05740123161a23507489676b8264593654a78412a5974976589803202310142a9705136876b56847469b52113254868a3877aa909502310442a8307169578687a53526b3799652431a4239885607a01210439668753123417658971265348554a8987630970124021023487a9568216494671a316204987852853a60b750423971a694253085354360745940319852aa6897716214032734a129086553467ab7560248350b65763712aa94810423193a520614783b875440517439a801579258369221403634591a2670859736a54906234b802a85785176a94310423126a98286957823176545746132aa35497805716014032,
  0x76786b53654a436752152a6498087800372a9301521470a4713bb5461a8360317954428872280a5567921403629852467391b835612a276915a364549870786501403249541b2687a547a5963543962883a8709210470152368969135456a8572149332859418078b76a076201523458967521281674a3791452425a193579360a7988601230483576348657321342576a23a648597809078690151425476826823704937426805293706548a539a519876130421658a14378935824761521a9473a48479361985a0650132025a684238964387256a321a6459657a8795931a8037012104463857735614348216a5a9265471538797a89360221047836945b5742843576a18261a45097298083059470132163891452486516723548a4375192695986a6727302310468a313784632417b68457b639aa59487856329075402120136159a43861248735b5a926437b634857567990a84021201742a915725a156317424258a63070087669598012334,
  0x924a371680532806517b4b04867a517654985927681032434986865749258167a493725461b3547398673905a801210226a842569528671a43415692768a537a38793850141024561b92854362583614a946217538a87776a95202310436898329b74a7823565913647296a74865791a8053012104871457436891243871659261543a6a3590890876a4597032102a48451853761045071964aa2324a960885579762130326a985b5a84163476953129358a69807064750794801231245a87690424805637524960739a6875131675a84891023126457284356723847364b52341562aa998058a797602310117576258571642a16793a29325861b438059a896702310446a472655478b3272695b12851349893390875a4701210674964587383761542372561945a4985360a137601220849541b827a3652961734b319a879a686070852015234823b1786274a52764a14951a23077889360659015234a6674394517a57291633298641807860a87952015234,
  0x23961a745087b3506198450642430a62985a987642ab57391b2b311369a472805b358209674a5274963a537876a6918015423954695715087614393017654840658747a6a39821032262759841536537861a2452973612a8786075948012043675824b7375642176a23548215a3605980079869a012143584625342883675442937506168391728a753a9100241576916532774632379245a81265a4059800a887960211434621a08573972b864a7361759b82943659498760584a2012103432970a86515673967582349a751843264898720659a40211037614a765438a345786141a397562683892137592014209a25187640353b84016727685943815ba9a28079502143672968846137537148264a269371a2570465a459012038750944398b354876014071ab655a887285194732103622508a467931836b071594203a164b74943228067a61b5532952316708a42b841067533b786104a471465358a897690512235138927640a42b3169078b2a805367956a34475764219015238,
  0x7a43759ba47812323649714652839578908b6a4650131023984710603a654784701956386252946394187a2103528427363b89623b172a4829465371569485776a040a895011023794679153086574a49017653528685743a61948210032875624254586230723a59476168a87116454a98103023528432471362736418b3961742a4a588709569701503228a6970543178b2654353647293452198804980b6aa650131726749265478875643329547061954a178326985a10023164095374b90a15484509173652784296568aa1721032364985832764857625a679304124a5871746851910032365a4878954406a353475960156283a20a4768792101237534687b5176b34526497a3451628a42908867a5901210371a249058366b5923465726749985436a8a50729a104801217376a628740532b46a375397054a21488146a29078691025312835a64576b183b3658a2462437951a9804998064537b011072657822734b54365207a5423790663b1584a98a9634100127,
  0x452a809163786753346567934a23b8561a74798a450890112023158a0764928b5416757463a512436989049870a57b6802b213437256081a92984876a36491395a8b689077a476055430131225743a6584234650746397581a3718923765496810022165389534984825a73a14395486198070640976a53011722234a57019866784946751952285b39489070427a68b5a0123131642a8703590985b674325a7411ab4a59619874678168b5a3202037635a37498b351644507615a324792a419850722108362a518479603685412346b163a9985a43635410a875987071202764a56574274a58596a1312456a980480709873690211239215407a3683845656a83a423b3641a8709987a605974011522716a54803926548b6475a792a4135899a4880779066530231215239417a068b12396870443160785a5965592b42861970214a33561a8079241465798b023ab284076b1920a5799484b1b5305871a42651375869b421a7b86a59624312b5991868495a4072031073589384b637a68104407195636252ba603741987213052,
  0x56a4395726a8196a453231659a8807498007974650211237a86943586a4371273964a9451b36753890957a4801120241253a897065a3758b4946753128149a34876075186a901320294a230785616738753a26573949381456a45498a6908701210276a41638748a2572463a3165489809498009577560212136785464513837514b95276341a4987860a927560122036895147169554786a12a597464a38538961224730213075448973b758a74625a1395416889050630a864790131228948715646785aa30169455628528743a69174321030275628469812a77961a42285436a890507a0876549012313832947056a19576a47a615493b54862890584977063a80122135638183564754781641a39756293897421874592013209708375945016839456a01562827a98214a597421033675948394658634a936a5742459836a5787a86103901120271a3468950245b385b61475639512694a7a87096a18470212039a7450263816584b596b453a3185a62870498709a7469021123,
  0x52789289634342860575342790696a7156837193581001242761809a45349b1608375586a5734324843759876b196021a2056378574806326327840595704b2aa83a39861967910214565478763984253187a642b739589a1524948759a101230625a68790143b53874318a72526743138a192474965895012a0668436598148261375594176a2984537870294a60152034974513086514b4a3510795a68795670a82a64821303278949763127315486934621576354988609a7540132027894637b4361a86371a504a53582749876954162130029378156486751432467a31431698a79598a54806701320254684157b23785a41352671a46949878609a38501220336a486975781b3426973459368451783490759a860121026789a436453127865aa4651739854239587490ba068370212017a86723475621726193a2a5436989050890a8654701241356379675385467429375069153817a263a8498210402147589546718534a1479a32362a85159487a667098021203,
  0x63142085a97b489867449075363651908733a61210542360a52814799704354a37591409815368726658210423496247153562184a43695213256a8409889056012773305a12764895867365484697023345890277aa194610251331752a04986587485634361509308964147728a2105230451237a6985437857646a79013098564796228210543487963925871521674841726a386314597698401023556a23971804624835238471b41295781a564986796010235368413427596a78563213271546a649419a298738702105074a76839503741b643716905683584290a4681721302551678323785641285a3b37956421659b467a139278021040326874672548458b273a2a317695583494618357690110204786896416782a52a14634a351987934685295012370560844367540a1573946710a56225778926919821033434251a6078965747803b4796a4398602192651a378102354768946853075327b0842740a65363a518389719695102124,
  0x2358657618418a763731264536245a1995787901302445a37619802325674376151723462861a5459848a701203947a2563809182675a251871926343419586a86775a014023041957268a39587635a3057643051682986791321042428692768531768a1545439627325194670925701480323087154a96638526a580454379a24320569967184101327673a84605b5824a67a435697258497191726819a5410323017a8285974621a55279431183462a80096798067303214576385820b793a58064792506365194568734a8974a10322164a2353b4766430a743209765895b711769a89013810224587956643928274a743562143621899598077568a4021130934a08576218216758a571693212943568764097395a803214012a50674893579b88534a325744386a2987940736a2610211503542176a809176902b4586b4a15a385344783869571670321205321a078964b987362401615aa7434596814569789758021320641052a93787584376130795486b13a60783649210425,
  0x73579854215172a6314596a2932415a86870976980213408567a87b4243765287462931285416392960987a4011350351207a9468654417682a74253ab1a6b985839609427102153035428a061797896b764b3936275a4859631524798a48501132034a620915877936785736104480935146782596214032381627059a47498437a305764398501a8682763210452a748795375a18276915235239861008760a569014243207451a9863764578a36950a2823a65998761280151042435834a2069716343577095164365180a7927868521402346837596852341467512a38614520048a0996501277330581a26497798683a7446723349560a71285614981020533a107256489597446313097643a15988778032a21045634553217962b1758a41a937286529418676580012034369724157971a23545726941243186559848700120363256471980a645ba31687912a3765382a41759568901203431a058274966546a791067344a3186920598185274023,
  0x67852849617852a56a273942356a80904095a8643032171341786745272a4b54723614398b2608875ba6a9950211304a960237851165276b8547a1621892a35877a58640993032140563a0287491129864b17a6754241b962378a7569a043803215031a50627894197b84538b395474386a21817aa3640269027150375a49b26958478523a63976b5249860548a628a497710211304651123946873128547a45619723a658a9753206980230416a8674557a8164463752132519a800308925960132745396213b14981472635a91635b42865784857607a904203157a8469618575132478aa4297631468aa46573950902302146951a2780358835a4435602a3680942771a16789610325494a6282b0944367a8294a530686517568708752a491032316724956314285a57314a24285193687906498501237047597516854276437652136a194209a9683054012378967512304a857234803aa296443986029665714789102351695878967044b85207a39607b4258613723a38ab96102154,
  0x7a823526497470536236a970586511438a506872a91032149845624581b938b62542369751958067b6a48237aa79401210321587269434a7322935674185439b746a980628a1037105623a947809553a647452379066a387948635815a741020122176085a93471b4848a764536212a458906a768932b01032175965632708b947a65023b97045a285a596438819776102314625a3273854632547085472603aa49a98461877596100312923a4785061514702b63868436597985b394867a5047901231293415a82067b23810674568475a4567684721099805321381a935b65798536a842747392651398064b7975826ba3021014358948735b745863a53261793189a429677a621050214809714036a582871648534a5476a3931286a579695321080214706a5784605537b8a6229b740a6149b5763a0299578310324172a98589721546a5469723183495208768b56a731032140367954934143175a6b3745a1269860582056793849287012ba0975325604b768ab034320976558a97147a658a8196102243,
  0x64573549284128653a3a4257969860589703a963a728102110467a3705466527a30439402b57149546983183768a9105212973a246054576a02824370a5685692689b58a9417410321386974387253b357846211425739664a530964a798520a02101835a729b35847185b323942657a98605a27098663497a1012104248654b972886057a497650a26517a1384897a064910321354a925304b834b0a743297605658a7a86983695173102214a369417624593578a25142a763986043480b26755973a021108867923b5049643a2545237906a538269874574816310201a6a9584735b4245b617283472695186508823a99747a0602101342576a8475932127618a54691b75a2049590867914b860132038674b574934867253a253b67498a0560a4987936105a80321129a75374693a76804564a097534598392684871063a1052129738644918725318742a9a625731484a8365a7099602301587396165217414a8675353124a7984a948656970850230124219a79571485ab8744179256386058a360910786593a032142,
  0x3a517498276554876321416295b73868a74a216594a980210036852a375b8458670342324560a96199213880397761024152a61405873967872532a94625a397887a6950101434213874658276113a67584b9421675a5a68979153089024032874312a6095673853a7962964835278629807101435496501437a82462ba780442a7936258791378596613102045861753493876211782653a35174a62594a75396089020814512387684175241a567832791564a4798396685290042013852a459684737425a862a934765641883a7765910201335a21068794652247a57466354472579080698013213423a10956785626a41641a43252784878579600132930a63128954773b94128655689a7265543781360314209258103a6748636751276a62434897870955080134926a154820739b38127509465267a37596471688015432356247890a171b5064829ba4853b74695788690276a54032113697a4729635185734162916527a3563b30498a27b8905021084,
  0x853491206a7012536b97417827546081927409215ba4058a982738b09642875a35973042a38123968410769467105215786459b573546a28314712936a0a605a3a94876958407032112489643875832576042769054335a158749a1689637102012728a9453b978a4578347692531658041a130b6857a946032102a5187352839663a42543269751a8b870946070b3862a902115454a28b85672467503279603a556a97243a80916987103214578043943b8576401b358a5976339285b97a280410a74a91210662653298960458436a2452379065a92784a675719884102013579433864572736a454239a766b9153748918a086510201240a5123968785738573a475094362879a618926441102305736a18904258654264751523a942b838079045a369a68032117361a402875946b55831459a694337959870687604012312352a149806762867a2769328358327067a59810135444a167259803021378b596627b8679458545443a91a378a61310b02617a438205931b280957464a49251797a46160887053213,
  0x1845902763a65496a5169b394a64753878050987403211234952768a0182b5076149576a36b7241874869a509258024313860473a159264537835576a13018696a30927782104548946425389456a217b3176a59286509783942a58604a7021103685a27548b4a8325763416a75286502787934aa96049101210345673857269434a58291264a5386a930887306299a54102110793120687a453562b4687a453a753486877098a6990154012213940852761a35734386a3659140156687205794821043248658176b9234862157a6725a13951305a4989a7782060210344867233845b654367a82b769143a9402a38795a7908610112050a6578294311945b82763b73453b5073864869a4a79658ba20110214a387250692b59087634685116974a47159869a5087303421241a3508976253967532571641a37288750a89601432465849752a235864754239706236718641897594102013739781566037a458430167955305286492789612103245647942398634a57542397068937186718a4263100215,
  0x5742a745315a6b242a591632a48809804078665930321171a65083792456478758b64ab2164b9387a6499087023a0312151524809673a27b968054363b1a80745169451398770695a80342124a680357921967b57253659342312b49a48684a6859030211709a1482376054b3218057662a691a547634898701542303541928a76680a5844637253806a97182a69579511b4203795273461562484265a348652909803079584601213765a4132098745286743a423593a5986279486a17631020512490513a6875673284a625928643581784657911040324578768455436123679482536980970209576801124348a2731609585276527a19421631695846a783975801430216a80327594b6382154a8917436543a8a0279a76801690432156a39b54923234a16576235a49189a579088673025687b0121044697539583b123a6746437259a3a457908865108467a901210215380926a74548b9674217b54a495a378a3b03679820602a1159372168045a42687bb546a834b965a5493987877536a9103100212,
  0x930a84621757643570a6b3156a4824593749a9693ba508872011b21579a7692567432527a643a2561098040658a4983023117624508713a989472b458aa674a986317672450b3a069803121557a8964571380816b45a74927a3b2a956987a184361695042100322953759072834ab054275636517a8681a21894769a1032043492a586439346a5843276581a6871967ba975018310220465342619847856a43a595438621087098905476a701221395632a27986545673153247660ba2a8700148793ab859013214739456a208181563b45765146a7298633987b7a095814a942010322461089537a86957385624a954396282b2a96a0504184017713654983548776430a429756865189171823562791002346028541793a51484a26759170563ab64398708a96587910330214225a013964877943b0a465233825a9471972a86148610320512a45986793126538745376286059a078407ab59326a8032114765844b50724603b52530a68651a78914a1a692798103243765a657497a428547a64826591093298638504012317,
  0x1273085469a695736484a32b14258a6877a3909876204023115375689527948437826312697549806548649aa53102a302110772a495478633465a74a29573661853389716089a541020125973a376927832b5192a7436284b1409478a665530211802641073598a7954883553167a2328a46948694a562b030121705a621398047694784a573025930684718766b2a9511042539a201475683754b6374a903763854962739682198410205138916437895238675514263799645726a795838041102487954872181657532174a32145866a795386901340241087a623599756243653216742159a46788914870b125033548a627091270b159846a6502346547257189a6871043236258a5706493857b6720a6451a1b964a38137975081024322a53958074646807a4269a5651a714a9359071688410323224697831a05576b8431586b3a25b754a84b943606797a89301210265829490583548b6a465b0286311371a8a097946741022358953a8b7261b6a87a642561438920a93796585104043217,
  0xa74653286349358a769425673184a573909642985078a011102985325649b36b0743209765589a711a489658071a61022346583991b543a5975a34254386210780639074769a0122188540756847813650316794860a25864972729412103535a97698146345267aa37156928578643097285101230469a93457857634b4a7963528a6912481924706a781105203659795313067a46301594789558424783687a062130126a9434591387a5148764765393a2960898732861715ab5a42100026794358349768542573ba65b918ba341b980a46385a7067902110213658734b95237682a452a7639658a19785791a60302140437194a542798153a7694275361834b6189865307a502140239275462854727653a394126755a987381a9639608011402a6475148257976a84529a367860581ba70943503a968403121274a6292580b46352530b4a68651711a9876598297310320457928958344a357364b928a436580a6419786025a031217862079541a3120764584147960585393918064b8a376579a3b2b12,
  0x83065a924717465483a165408153a397760368921504201a5482796367540796541306418924683a7908215a32934517a3852653b917a3821965067020689578014234754887957a864a35792342685109623896504a012317861a529740354384130795403915868725766a9213042574967b5837a21479a15632518940030682685012374256381481267a12857643741265a85a48937759690043012961a834728562b867a3597462198784325369907b5021104732a8451984647865235a647216988469537a907b5012103257a982056b7a864596a0736517416a348905197481032324a9856537692382675127a4569b48782b5381907a4021103654738378b95a6434539167a0b569480998773a1a5604012212a1842743297a35629431423a5860980406587659a0312173891547a062674295b672645493285a0a06a75989847101231338a46085b534a266a23450789438177913861672a4105209863974605652b4a24390a56458971179b85628a174103203,
  0x3a9861679245136b281ab246395678473518a907a5023104647388b675470b33460a572864113712a5ba9906841023255a967246983471682521374569b56784b538a907a4012103764857b15b7627a62159463582a0a08475989a406012313864958973ba6548242937561968b547090137658ba40a012213a7468248b525368a4794137526635a72a0869598901740121031a4302956874751232967351182a5b987740603a962a803b5b489a46213951a72654834651972a595932a8761078602140373542a5b9664a3724236975150a899780680429a847650121137492863b4a362723619414526a3800a8998067147032515365014789a228a804326794432586a96871539067110423580935217a46653b47685341a6b785ba939879478236a049520110232a587785445876321921b764a30ab584476959a6920801210385693945837602a455327640a9186838971569a437102012586a939b7ba53245a1294338694514076283776b5012180913658a24073554407a961340518ab768693958214032,
  0x874a35972818275a34513264a94986439069ba658025302110743978b495430768432950b765189a169747a610a8310532272a74689b3a705494305762ab485118679986401a5103223825a3568494837a694a251630b63509756497187a98040132124954962383746a374596026189153728916a857103024564b21759846587a0211b69a3a318459843a27469632058a3201074a6985479348253a4962a3518605175a309a790b876840312127825469274605b82395a064865118827a39106753a10432989b37488a724547613a425869309a69862510501423739a73560454a372354760a91a48128897269658751104203269657447512723614a3425961006837809987014235765a874b255461b3a8493a567139806a78a4225896794021103a974367594725063a35702a4658613691a49837805104212788754957a864a35792342685109623896504a01321791644238765118a2654735714a268659482539a0890270138ab6298543617ba93622386945400879570675014123,
  0x349825408b758a743432976058169177a66058591a102243a698835645723646973a53264851003507a8920121744a501837692657975406467233b249a8591186a85410207398561476b39287621534a5234679596339808a087725a0210147219a658b7642763a485154926738a4b2049865b78592031013742a3817952743a147615323829a450940388601276538a6421709569b2736a4546072b832450a7898784610231565408a21739b0358741926436975859a73206186781032457652365495671423425617b34258a109a9884601270320741356a894865485ba496502338209a6572719841027134a968205173730165b928836674485137047462210359968137285957136b48152947366948463517a907a50231028675542698143768523279456ab4678295381907a40211037961974832284613a7b563a921845a7290a835987066503210446a46054572b08659670a42a1b918a832169895774105323698376745263a57394a11964a23800862a8770559031214,
  0x8732436985872172641a3382154607597a09850123463604a1279588b2650436794a2823056a971689a57310231479326947554326472536a325684100306a84590121783a5617204897b26635784760232580a451189a9563102374369041275a8698b3a7057653482354965878179162102034451329870a612b5870369b2730684a6934851671298570513423579653986214a1756872561a48961432077aa985012304924a86105377562443b78a1723619559614820a5998760123045a9847490857263027846a243079a595676532812103480612a3754956a1585409a3103586947786827621043226401a753989687523a397563984562784612531002410a562417893b2541397864138260753b7a16092885674045123784375973a15845a971424256831007802695a01423652374647965337185462236149b589aa84652707980120136452946052b6758a35329074aa168a9871105298671032435843a12670962435a696570234260958887187a954104213,
  0x4238565798326312754a294156739a4638797658090140218a5974358a7b414295637238649a907627654801120320349a6157843a785652769a43850a6996478392501043216798782545438643625712b548367a699087540112032a08731965479b42854237b963950a4217686987501043219205146738ab65253b744726532a4906a8698195141003275682593840762307ba4974a065253b86172a75968910214338579b87392a742503b532749066485698a38a71651001242569170834a341506b879476175a24a38389865936705021b241938679517834623a657814a236175a576941952900403284a193280657526930b8717824692855761489695001332437968534897482a573634976502865116147a859a410223036a90872541052476819bb42381a572458a54606b8103732288796557a68b142517968365149764803275a01423047a285674a1523526917a38256410779350889012346830a4751629b26a05852769349320465881819677a105234,
  0x8764a39105256b96528a475859a27899678a3706401423151a329780466b26283762962a4854a3a0879570143512a168054739694786269532958432a878607a5013241923014678a54b868b3044279a3625859173853961210a0472518a309764349b1870568756a12577462850901324346791476982587621543b52369a45a3980498a08775260210312357462745936342a857493761b29585206a9806a9718011034369187a240541b20658797b0282476b4020939b69b811a74a1585a632849453b1692341a75285296a1348687a879751465a012003678428456973b6527846a27943548238971a0906ab10251347a12089653372b615089456834b249653587897062a40213171309a482576b94207536812576480aa643318518915997a2b2634016a0829437559376804b20a381b7245b69484509775aa98323610123798464825761725163a8632195a97460897501420347723655a8263446275912396458894750769801210332789458274948316752291345b7659476568a08a3013021,
  0x91a586074326b82710543578b74496a3745ba8865960902132173092a15684b6039814522687279a16388740359765432103629145780a5479735a44376532ba65619b96818321020475689b362458a24583766a2379451528137986191024706753887964563a528475423a97613985271683a102410170632a548924b5938706618165781357824576a32410386407a5192102b47965862471794638021a495876532130368a3285b7574ab132b43257a1069898a5876790506490121434328794167b5578164232a9345676576425a9b90a80120316578946055a8b40372937a5646117279a6085a19821032433592643056956a473432976051b19897416057a84a10223845296a846b372837a5923a764106a4975087601894982012153359a012478619628b846a6b543589147a790268570a5904323191350264a8717562467585742648a298706ab589390a403213153692a817046724934806752b054ab1a8439508959a686b21027312139408657a769a85274656523725340969078013241,
  0x2563018a7496489b7b48a51746915288709a47a53605603223173a5196048259466857a39424a963851a37325861910420732947a105866957b83546ab62357428958ab4472836792a31000116435192087a7349375a8476523a896245611a95863102074950613278a447267630a46792250488941a1835967102b3535a01764892758947a064327b35864591a13a865431020278246a719305129b07564364585937b85a49288662a4790312102341805a76963876a2a2766453397587a8950401432117a680543928352679b04b4a66549318a4375987865730122107563476952684a036325a79414a78591348258710302183593482b82637504592a04736121587139859966a1020476a079541308716549431750668558226ba7827921034327593537462426a083926504a86154a189347916851003276835a53789428756379a64028615192416375741003283a562810794648b5837674249533745079806956a0213218251906473a67975a829646853357487928605014321,
  0x7802163a549b482750344a735348560a53697198a610227134021a75986684276ba546953395046a538831740910227196408a251734351b7062853764861307568942921053480945137a62254683a425633925086963a8817915410420764379536944a7605429357183675a1278358a42100261685463475542a337956438562100982706a8390121473a9012756848592430784253954826576a69a11943102307834a519072620934b71656407518abb7b2b829609a71944812580a94701a35682756b780a34623539548265346971849102071604a731852987476533927698503b441762693895a104201764359608424a05b34372566515a8193288a69174a103207876595409386807a3432765538a1739167a5968412102204756892659771a43716a553814260a90680952874a04323189a27678947368b596a2481256380047a57a90465032131782678965583a246251329645809043057a84901213781940325a67769522854a71658691237046a9a8957018013234,
  0x9a6237185045237b54270a3985034a716296938956104281358975907b3547643297605198a17a8b616058a49210223465798186598b772195645a2148600697378a504a2043231175896587b75659a26474296a588080a4076349a20321318a34012976576951b59a714636518a2878a07069352a80214343156048a7296985174a374a643951828716982a03067402b3b5542371a960834b0698721b679552062358787216a3105344a823364595274a473516234285a609890857140123769470123568a643287b4a9032636298455b385617491020716a791350824978b7036a509426a35879419172866a10423576594739658b422a6414635a2890738965048a012137987012564a34856a370b46946853929187192a78641023052a0516843976489478532a7964398062a856210a7410235120a5941876389375a853764a890346319a68529507104221643578546563a247931342586a08030659749801212750321a8769443893a87547a349650858965162a143102207,
  0x2630a71845958974054679a02532a94682b658746a102331856348713801a54065913a56275a82793296708213044969645b57a187356921429168508064083277a0152435890768108a6154365190a856275a82793296372103445316a99438723162574295736156a8182a679895030214042786939768523856a524a93769a485462a933748521000118657985274654376a327650b44aba899146832978510021331a2907548689567a7384465173953689417498a26a05022031798a674593a68159a162442361a807385925360124708657a3650b442b63535407926865194aa97833724910208187649b8459735764841a397565862782261345a20113039a73085935274893402765a54619a681b79836712105204a5457364a761723514a532169400879906887201425357294941856372865619345722aa86315769078012403873a54492836352761623147a55897816a569890720214035472346054576a2273a9046156a89261a909718578103234,
  0x7429a512986351a478224936571a476385867950140238642765523147a46a512334268510a8758994601237094601275a838263508435702a38246a5579a86196410327148596a5173b8a465813721654964289136879207a501420376638b18b154572619a4268359904379a805620142377318a58567491a875441236a5793a494815692087602120379a37386ba6552a63414325698948680790452012317538265873728165436921428156aa87609944501237095837697615a53261a442586310096907857820142439043a81752673564367509a542690849128369a18510423779267683553246253a132964580903057a846901241790641a258734728564427a5369a5025817638a91461023097632365715784a47951a3382194506a3586489012270306512847a954685647b9a05334689024a732196871023516a4534794785013a01479565828067942712a86215033649848356578a146715a2325416a0399637584012270,
  0x739596832832740654270a65362a517398419657a810201467894789651785a3296315a7532846144095a96780220313675208a4915743275148a42195648196a2867a69870301205330a25718694864573b4327569863045a70860875a219423157243b8655a8743262b3675948161464a9593181302078740a216593624a28357693965842b14769387510402185461463872a792163453a6142008a750987960142537986583744513682a51624739a6484725691078012503593864927547326a51326147b9586a817a5698907202140361793b73b2146573a62131568a28090680a87579502143454796689765a454a29714329165089807703865a2021413271809a4563157a34549a326463295b87078278b5609a03421185763685738a469732532846510089450a26930124171356048a7295976485a3b4a6439518287ab982603061402317526501a87493563b50a4732b32648a5516899a716841032075769484564760a5323b2907a5615a4389718674298102013,
  0x858765446375a1742613a5381462827590687901423054973690842ab05863427906586518596487b3a7a4102231793986473a315786441a39756568284262347a920115067946054a3807b26b72a093958a15b612859a784161033248696b472b4836547a39246125838090780a65957a0342116a224b7687a54064367502a6511842798308a9194710332564a54b89753a0464329760569a8178a16907535812103224394685297a4525462931432a1950898075078746a02611398975645468a46973253284651008735032a690142179573648538146a4265173342685109675a984201327073189a348781a37546152764399a4496815a6208750221035651454687a1729164a46395288097a8726509014233956757b4875a796514252384a10a0609287489012363987257647265a176351245281649080a678a95012334892747852876414975162832149a076659a485012330853012a647953a3608479a6362598a581947865132104207,
  0x3428756298575481672a257346b1483aa67568099401102376582527304986748502a9320a6458a3b68159977610214324a80175639594761b803a7627646a05439878491a1032259568a73140240351b2687a765749460527b9688a131032456275418a903519320748b7686a98a1719648375640132253246918750a852b4701693a170645ba92541762938567013248850a73914623124b59706621645383612185879b425303679532986274163a594172a5386a596788532079401240168943658a06845370549615942587942a67a20721301386942763b286504736423970598a75aa4398628754102011649397624b58a74293750661987851463a85174102023368734913086a44906173556a258a297659870221401389693787238657a6932348562108093076575a014214477426858326436792126845398090720795680151438543567428423760b527640a969aa87914385795861020135732785641527a1389421a763814592a60a699785012043,
  0x73a47458332758572643943856218a96096a75011420860523179a4295438a46297538a960422187567856104013270a13854969785543624675329b4608817b6951a4100273852796524b06896432807547935a02937168685a7414021382a36240687843675024273906569375a98198474a103512a978675321716248a37a614914596a3509828b75602104328794983754756a2854971a33264851896a75049601102374a3865210964b712ab85376542114865a250987897360210432a3197854067689358324762954a326495880a957a617011023581a936287431925152674a36297a53104998768658a703214050491628a7321804379b6b687a513427a06359405417968a3152804278316978422781643a423751b668559185630a7901304285973576431856371422341965aa67093867859012042345879462735857164b23296574196aaa3839705680110426537832417986583761a2976214534b598756a90103424653632954871a6348723592a764a4521a75a19069021083,
  0x582486b5765478023326079a4514871237a9860659104231687728065453760b2a26095435129a17498968571a10233458732429845b3208a2367590486518194736914a5610302762538579462432086a524675093561394818aa07941031276243942069835b78a02243970651861467a839a574103521a739667425935270a68437596028b518693135847a10012467849459b3247520627395064865191468a7319a571003285237a43760535764262409ba35a9479a826817659810203184512a0963703b14275962785792b65039072a3914b4aa108588679238574654278603257093ab68a964a985075421021316853227469543a5207854237906963876389a45a741001214218307a56976b53091824a3859a3654a47897866704501232195184607a23b71328605404732a168563bb685407b58479a2a93914a527180693b2936078514726a963a1729485807601352416254907a835329b640787a012843b96048b4662179529151a08ba8773564426735a572643934856218a9607a358014120,
  0x75947658b25860a4393a564078568127139219768a10203469a3443875ba5684734257906589817714931ba6581003223819207a65449723167654a468375438690870a590123213a149786502795b0621483567386127858695070134242751a406839576461539a4234687549a86879705a0123217568346527148354a381764361ba9798987041ba5a69501322085a47368a2857304632a479519384576149286710302184970541834761050491765a653589283a7879621034267345534974768523275640a8611952918397861003244a7310285697586b7224a165143784870a09630143259705261a48331b482560756122794368117359a756a43280604132a8795b5827149038516173663498754458a7a32210531872a09649674845b765a632413a98008697718553a0324212573869736851382567aa241956384a461a27958790420312a7510386949785461691528694785870650a301324226735280496a347658227905a4365916873159708a103124,
  0x96782542873924a167539247616a888473539690a401150242a837916058b20179563a2456650445a828817a97104332237184237955842763a1956278a4956389857630411025238965274286457439576189284a76143a9685100321846a217035971b390642556835232947584a68869707a02431162a955428353470a429357183673a18674584121002695794346759712865a164439516280680970a7835a0234216249510a37803b478519254b6052036a8480284a9b96a56313772154937638432865542614368529800978705a7601143269547863911863572425319647984a170a4980a56785303210263494386726187a423194253b750a8087529a60ab9856021134678a5343658735b42a25914376a65949087810638a974012102238a5787569435864b23974561a94649086730825739a01110264533589764b48316527136754a2a08540797938980a6021b1224a5934724326508732457906a1987571698186a531030242658733759424268735169b1243a98058350a779a6968011240,
  0x354288b297443205725497603567946873a05a6819103a124a3768194061a83407a69586525822498315746210037593724294385762a634907168a75997143886451030216892542506734a652924350ba8a6759768318a474910302165349942703583604257304b663b7a99416859857a10821238a4549725643856725ab4396861518261734981032708744713630657143061a5756278a824932a6098213045327537b485487364329567a18a9a98167948065513104202a340968103651840317a56856287b728942a39721034534168a42687532a75845197362567a69375823a0490214017586343795665713a23a61547b5709648238a1901220442678334276525178a43a956275b67693883510a49011402984206375a168537a5ab639731954688778b490a5206302112475493579643a7856452693078611933618a97851004228543a437913501a7504671a36847769285980562104327373856425785936a243425681808067097a59014132,
  0x42a853697618a7354249157639586a218579068013402573869746538253764a13128546809706a0a38975021124542867623b241a7385437956215b37693887560a4901140286b837156408735a0946157359857096827164921043287495673518457216835429637a298689041576014032674a15297853416a72a2365791469818a785239065021304524a7665327b4b2367a539674502893881975968a3104021854a78963723a2068756745032a5415a1798699863100214687547694854856274521a9765698137439138a3021209286534627911734b6439a5167578843a657990a840132026572ab87569546a826215a947143887723963153021407463594297634136b5539146729b587365a879048a0212015187435617921734b634925167684843a657990a850232011a3209657842946586357a4b48963518704b67538a0a90312127a3837605478506549603ba186b519167249a885971042324372670542b85a35346702a148657439172988a659102301,
  0x546437859832671456a721354357994608168a70132028653958616531b4a8234591764a7067a827253901320475682049b24a607356243ab07a497598673189684a10235165479153476501430176952650a2846a87a4798213032784423b654752062763509a865195a1948267147931020386389375814523186763a75142a570864795a96301220467a34298a8547342937506816b7351463785a941020215973847134750a459310a662578926a34697538214012563984623486750a62a3579484573592136889710402176726533a751543672a4325689800968809547013142652b2857043453a6728692305a789177146a0998651032147a18956978852a6734931745625648349568390ba70212012897a6797236851a469348653218097060587ba4503141249767854353670b2424369075a395182794188656a10301258926925b64ba0532526390478a4758719369467a8103021938a126879371a6425457216935b63834279610a87021504,
  0x75690174380b861a4794375601432526794a896210532594688495627865304536a4792169927143a8571003129a23587046131b82075467263426896473a089015532832a4971506b31920765446149a395a6874380987051223267a59348013198b60754254a1b0784636781647a9a5905b2233172849a506b4609218575032a47686b254b77012994aa015b8516a9478023b29130786442875063a7b954156188695701324a56a30172489b492617038a72250664854879796a141032354a680752931523b197806682749a4605284768197410323593a5217860451b4806372867246a41715647395a80152391329876a054768205b349713564a2137a830897026415432a17658096b1507293859613864283786037b015424158624759845831b62612947538a46379862190a54023107927642375b35614b272417536a6958473658990a840131024872965084b7a6582253706a4563748246a05a79131023194523874735260a642a739515932857614988746103201,
  0x21a43096578893682a276152697514689a4075014332103284a569784307b695212b4671a648021a489756532130a47427659632708a524359706a585986849a1746321020316543a4396b8584a72342579066b925a78a631948751003218a132706594543b6b815a62618547150887049a670123239a1320658747627258249a685937a4879a6013014325450813726a90127b6938564b83a1727a545b02465846807332199a321a8076549768653127a4651334a78700a9650143228713984657387365a4141a3975669432218674820125032a1409657886568515473632a7513408907690132424291a0586737626754645b235842838709061a01324920a537891641094b76835275a26796a827565a004893bb3142164a3719805214b80725395a2729b1294a1486a66047380371a53290a1847564b89672105583562a25a9807997168410433269439b716a871035374159064295627a35876a821302494227685341453261785426193a868987047659015032,
  0xa768374640657134061b595622a9842a1a9408721033594375536197254a184327569183788670a2954601430264357435764651579164a389a9227a087182694210035728a47235865a5a67132235498180807490a966570114233a89176453076104a1697384267506238755a89210342719847946383a165441a39756586283226473192017504a237698501b09318275655794b4a8450876716a93104322320597a64814528169b073729668a4450728514a95106332657833472836480742975686519178134a62a491002355438965873726854439576819224a3614a976851003215640a3b6588415a3450716a694769387782195421003216497305a82643b85b8a4695415263a808a94770765b90211235274934752387a0642935716a5589641237a3481002612a38917450614b830567976525611a56842780a840219332831a9506743b64805197541276a0b9a785647318985601432214a3906587247b8263a72935a19783560a8967054031421,
  0x3a520178694240b615987b3526096a8339478721a610342515a43679082638270b5949527316984750167680234511692a0385745b9430786274116418792586760a023451139a407865253024b6798064602795817159695b21403962398a8726503642a739515492956184a84716103207259427168a375682425a193676870649837541a013502869451847160a539075a4646aa0698235174978213032872437294378a537259406619a25861948546371030214675317808574a497165032584a620947a51896213032254436894358a735264b0a156817a798417693510302268983752a853674293750661a38741463a719481020257a3586473a315786441a397565628498623475920112040934758850a4159316a7464a70a69827185936215032874978010741ba49016573862553a62738499462103526753764947051a30417695528649869728a1534210032394725244385762736450a51982897614987635103021,
  0x804789465067183a430167a565948224a73687121309516a87323864745278631347195267398148959624a021050a592497b33745082a526397041699853181372675610208436501a248795b988743a29764435865797466183151023203a25190684786917352356a8624437528a769854902113026a4105987363972a826516a8132574a879645014320540123a9876163b07248956b247928041790872a09b41a8155a38992684703532780644790a63565984131478967a10212595764392657b4a860355347290692758a68379a31810012435a2870694162b1079854438a647395437529638895270211607508447836854617034031659a68722a968a971210534036852741a95739b128644ba29054650a38b478187103256839a7652104b29071463587b6a860335489268717910534245a91068372716b24a87245548395a3a0819065790316249731a0624856748621751a624857930938097601345272a0865943130291b486568a72548653351267a897103420,
  0x2439763927458273165844a165329817689750601034247596339624805832a04576743502a58281679879612041369528295467465b8a45397602181a39287a47146931032501346075298a7635b685b432769438519875a4089347a60211201475208a396b678685325a461494985318705694a032127481a57296035867375a69454569378149a98867140123202758a0194633b1869570441566943a63529418978a7850213203a481725609b142067958186557a3a64985378671944a032120756a8382b791563816457a6741a9325034953a80921670124081348276509a7b65082439a65839754a95398147601643021287965374565431870a3067519442785820793941821032667435439765016b449735061827032468a71a982103258596a738464a6157349761055529324678178942100239468237015ab358012674586379a1a345a7399866897502412073a289605412b51034968867a3592896a42735976a7540113204a691285073637748b72b186a1432758069869013425,
  0x6a28015749319b576478173564496518752488ab60a39032120435106927a8763b97a58432a464365998759a85340761021120019857624a3b264378159856744750619a38a698a35941b732102069518a574698482675313a4519768609743807a2a29b4021503576899467b334605a275726a0344185a8719890245102613765298451672376a45137251a964805968a82730120435a369824716535a36742839612a754578709681010432698355739440716a394150765240728375841a92103262a501789463793b43576620a4435865789679145081023217635a3685474528760339b607a451a2897103592891026147865a5378b4861503797061543820487225a99121063459481623842753611285473a671394a29a58697097685032410854733491675a71283495276341470836956a950120287256869183454326781317954a29536a837670501209487493947283563241678a693541725876989165010432869349476138527658143534a7691958380757a010622,
  0x37985385413576049045163a8872620932958a72101643a419260857b658194702765412083a918b76938a79650534218478729435654a2178393465172598768091a65013042754868491576732485123469175598867029a630130425392361895754267138a593147687974a03a685012042654399438756825714325631974739948071656012082479865836714a127658239154675968248375090140325327943281756423518a471a26535a17a46896709801402358693983175347256816213745a97296485796801402334501a2798667957530a4276336854781499631a4810202576a4284317552187634912354a795489a6579800120633691780a4521b64275089483a2b70557395946376886901342154829076254387698a2b760463a705426397195858104321785494605637250b4572a49361458a168a068a97731032215406954783b01a486731a4955280482772956312103a657a429486b75680744329076561758aba110645998102233,
  0x765384375b96b587a6411429653748390846a823072a902105176a82345794785263a32175a648600b9894ba60298741012153673294259683407a6426a903718717a8931826044a103255a532446795853607b43290765618a1a849807491a6102235856a73738b5265742a3947216580534812b609969a73802114065329379085673a42452379061529a94861576a874102031587465789b21476213b5b123496a513a494987a6682570210304968322753b6526381474537162b89a483798265a79540110a06a5849329786452813a737496521694087803a63a729402105142658a897b514225674a316715a32404a3908169897760135205893427165843756a2195a12374870649839745013062584799541866a27514327316594438679082a67013052429589643324680a56730295a4539497a6287106371052817043914845816037304657918872726a3258a5921306447583a241859578364a2193245768396217a680597023041683953b4058543a6245237906967a9968745812a47102031,
  0x354a912678857146268a0546139778b051204a3973a6489b310529148063752a856b27a4685273642b98710a4969a784030321155128406a739869258a3456a62397521987078460401231534951a8702665475a2467b26832745679a0881013543239684507a1b4316089577648ba8a72543909397664850123125a3170826948766745657129439152875a68090132433a758186235451a8674247291b35354b34678b127a99a02106058a238379455246078a392756043a786b710399258102461453871a9602b950728361674386a52434b4985a9387956b70211a0487584971632172654a35b42916a3a085187a5987260902104335642943579265827a439267153a0894a774a38690861011250325a4786901b927061854a54817a3432835860974796a0325b165a997432b861582a764547963214839086928570754a0210318a934625794765812b31275946860b98a90734024a76802115337997643568374052b340a596192a769821837086a1052412573a46056325a07847690a5315a9a739186794684103221,
  0x85710426a931b534674211534b4388758ab707691520602a99a415a90287637691784a6439864a537887056904a5032112516437a2098b182097634654a5b7918945786763805a1024312657328953645372b8132165a97608a473b974aa28046901210548675a57268964852391725a36aa3980790362a54789102110417423086a593562b6153ab67a153401871874705b984309229626154097a3886352a164592637815287a9057601423440a631829753958b2170656b874563b471a97893961a48541200324129578036a2b53071698a8b415794987219866a25705034213382938b07642875a39573042a1273896841076946910521565a421435754726183194327a6608572a18397908956a032104785429873532870649736045a395841146a80796391025124591674356715368ab41697523708a92a190827864a3403210595a176475b9253482a4326975180b9a7a7684230968450211038652979406858374245237906923a11867aa57958410201387639476b9382364a54239a76a95381148a7650854102012,
  0x7638759412745a542a948365079063089685740123127564a7459157a32425a91638498070984a068267303211573a6637513564a53729248658070780a628594014213875348639425a65732b365a1807082907a619501234479325465073584a62327506613179a928316a88759102044064572a8391397b68415ab336758468a95bb974a25370684210012461803257a9375b1721545973631694498764a895680302aa20321a59647081756754a659318633218742796104325071a39052846693673a2969513287518778940501436243a2198760516596417453613598724532687803214078539348760a81644536719248726798153945a210302462573541586324329a325a4807096470a95630121781524739a60828975134a659674961b8448775a562903213024a81906753634a5265ba5247345824687978001321974822783554361a2795362584907a09805696701123417a308259648b753286ba16379614a19a0377a0519648043252,
  0x53a9746280178494a7585914323186a6572965703124062537a91804432798756131976218654586524879a0132b0970584623a187b4431b6537645986425a903b9a379a5788621001256a9272054954730a4275631a9b84986311264a7781032058432753b786543a784327659819a47169b65950a4110220367349869b33a4714396554316809797060585a48a012212674a69138876a15472923815a73807a520859401423668734925b798457631532476689a0948791804a30655a013212865273850b4543862452706a6129786174a95489a11020332431a076589653b43a75679a543860b438967905471a8012212753420a6891564812a364698348173a987056790503421212350987a46b2635856473a42697563781b4a2487935a109091b02153274a9608725661872746156983415298573032140162a574356792a7438473a626009a581798468b25049303211a786a51b3489756b48a432765680975a4a034859022976021113a4825969607b5853b60744276a8154907b96a8079a318543103212,
  0x231589a674194b7268536aa765831a973804978601950342124857965769b363a584496125373a04871732996a2084a021150745a234586932658a4529a73661a9438971608274310205164a273493a45764962750368115384819727b6810302556842687a3487535274a066151897497831564310202984362a27315941768532a5917455a43296178920670143087964546981357614a041573958722a89358427a210063657a43b0549285a73547602184979716aa038921861024356a8344398740715a0456a1279598672a285490b210336846534753b4305760657412a785328a9979680421013228579957467a631264a5581630701a63795809a840432127643a429617a648527a94615380790838056a9475023112576462831736452795a5468b083070598176a90142328731042a6599457625a3864a4658378589b770a3b0194031212932150786a4784181729a652413972887a06065590243131a5378926044769205b83608b5a394851487961135a476971320b2,
  0x3962757490b5678432907656118a98a3947565814a1022035a314902867143726809b7586b98456905a18706973a453403b21206a35182947796482b1534a835674a581b39749a961786051230023a6210748596787129a4658138574287606a95014233495592633a46802435a7966811537879681275a103024385676750984310b8a627ba595439889a74b6093260a753120114282473498ba263754a796352811954882491706a76a1052038416792739463765214129653a539419837862a80702140516572973b442356b176a45328609048a0a847297398a6032115a3169854937645783ab65ab37319862854097a94276a41582010024576a2b653274a83453729616021a798098768b39044a031215352a9883746b6a454397652185909b541487606a98a0701221357a9278596446a7a529467361a4381934a8706218b103205893716a47068b33547142ab9631986ba59072a381785495420160223a5689769843b35a78b462a4541398b357249a875066a7110001245197a0862367b132b68449275b20821908840b75b917945051aaa,
  0x93615a840728768a79a1352682719326698057015434857344363587610a5041769342872a0796594182105237619848529711342685b521347966a9937a5a6708502403167873448051736307146a95924532a9643878952100122a14397605832b8129a383564521796780679401534249784b3506174a47936051259a482703761896821503256a8458146076a313461970a872240a398527692104535273886714534a851427153a9850749837a9664013202763a84617538754365341a679958438076a4591012202382649786354167a362315479587a41735a06980142023748692697b442578a9746532186845b3298a072906a5011103915a327804662453ba79463a463587a050a89598964710123126a9564397374a859a237456658192379138618027a10520427538460553648a4529037661a849197a3867a51941032023a650172984846156b7374a105b84623a8496973a95578a32b00126538a4b680986a442a5096719157384732721a9846103205,
  0x839983744016a5354691075204a27a6375186982140328a234509845832a5723690416a284919a767658751104203387538074486075a334276a595192a89741695023810426168784756953786142472153964985396085a1740122033196528673414531682717234a65694947a57820890250311374a9896b4a83675169715a241583476492a075908860221036a89485b5ba643284293756189639570a01847750a694012213758493452b83ba629a4261350a5087951926a876b098702131437293563528470b5240793a61184a779a6869321851052042369a8764b87235a5916a74309608a37a74695b910485013212431879372b4a536294327ab156b987056208709a89a5602141328401a3657963270346279a4358657974819a60581104a323526a74398478a632553127a466805982476998710a5401213082693345654607a283527940a618b238971569a5371020416945394a0187533946510a524037976827592182130465793453146780543016597920782478a8631596210432,
  0x2438652185763987316542637251a495a9197868070103426589734657b8a752034692074a545748381a8990a210231671584662814597342a6781134256795a59a7963082020413532a17640984b970826317582436a56328459986975740112305a4910728637842678356a6584487532764a950132103298105476a64975a8674549652385748786230132106484795631a865147319376a45951357249808a678a0903210289475967b262475a81a7612459485394382aa908076650211036974605576b80a225970a364118438732aa69951741053280a96015b0a71843941605742875827933694a68215b328975b072484a0364372560a191472869a3761a498b105325694569384016a5509174633274a24a877685901215032a627806b5537ba46320759a495841164799861580710322396543517663752a4125a174b387046498276a580132098526538b543216b7154a2b638600a872679a10739985a034214376993b57257632a4326975180685a47a40962905a884021113,
  0x937846569784458267b123a14569a79472563a0895011032573864813576248675314321569aa976149978280501403265834764514506a33045167a283232a899778062101544265a18970339b820167586145b67596834720a980513426573997624508a54780b23429065a6187193a5968710143235a087241692b87195046164ba0837204693755186237a9831452068a95837564436b578a379524066519271b28a393710214041a9526780325b8310796b8a43607567168a8529404512346a8b9754653740283940b6a71412b6a1729838069105253143865389576428657a39731654a594162779820890240135769256842943078642976503519721874a968045a103213967424690535238a44523790686a1714a7868552a910201392a68715403873105b642a7646529452945986078897a0312136259148a703431b2590785a649695437681726012453850634319635b61a085047a631a872679a947852104326409347835354761085039174a88728695157a6210432,
  0x3269a71540817b2059684654b293584498357866aa279031210234a10859767646752269a643725488758a903014321461587a093253b9012768a8b126a54b517aa86859970403412343158706a92b912375086456a6734694371599085a14701223873424b86782467503372b04a5915398316795a9682102041536784452189b138547a32197a65a84747986352900130267598a52864948a76234729506691735164935884a7100321941a2608537784356a246798637415870a98105960213242a6310875946396573245a65379845870208a60143214351806a7921b3295860765486a89374159a760a195830213247842956930452430a673490257691783178325859a1024164a673489304576b14501697369a86879a7152042130526490884369450a8630659471227478a932657ba21015354a817206392b98036471b86a4925653452986578970401123a75929142865b2b8a7541352147b6a99163693805870130426753695850a187363745960128597209362178a213044,
  0x534a1096728674726a26624938754287a58903014351187396204a5b048256793561732a049a854b373899765862214a10159a347260867541876234661457851429598703213056493b805694a063843725659a725693421a87874a1032013a645675281b46a4a9123486a90709873275608490215316712538a904b2948814a6467523198a747a6537619012350876a46b5488342549562346a559070873279a08960211317628b89763a5645761a283648074a397520859014231653a836895438a547452376a6147299148b875692310200135a810746927647a2593695343257987088065013241479876531582a34357a32865807904603798520121643a48790156226b9150847b8674524659b05a870679234a980312313710246a8956781052b490b4a19434360957b7269182578b58a01a5a183794062692b0871345821674512a579986705698a0324133846a9107524b280795611b0365a277958419587693864ab32014b875216340a9b6246543921a4a5635947280798865012317,
  0x8a05243179690b16396541039687586277a582a210434304912758a669736549b70a4a6827561489582019710423375a8367915a3267564a462580798428a79046501213338601a95427485263b0a42059425867578768196a41023315142a06893767434365a7a12534856976759248012310143a9682705476522a73641a69132567a7593841a8031240436975941547a84275a328658079060693857201213490751234a6883464b7a34a96236902857a658175091023415a49108276396846538159a624b4973528775a64903121095a123064874b3276a47956865443715806a50179012238874a2910653b3192075466421954523b7538a7a8294070316b8879639471a71585721a426a307698458a309620123455439b369448162562733469280787a79a506580123415a132706849869172465a815637415890698507a302132497328a5160427532645617a385617435286987043210572938461586323276a4628a8070974a095658012143,
  0x697084865b57a6815067a149872240a385527962103431863a74379528617b41532647a34899a41578308960212058349107265a76958269565a43895a28768740301423164098584b13041a664019573a8277263a27658421059374225398386574497265036851437a81a49758610302123968421837553468a4a7259366954861a2875170901420365a08478953501766095713488728246327615a21049367824534786482a633479206565193728194a378a91020156295703463827b59340256a6514792691389838a171052048436752175964a318252a97134859472861672809a014503967a59b5476468b4275096357a5382938416ba8472103201857924790383a5643297605ab1957613890a73864a1022410a489712356579123486b6725b94ab628705068459a709a303421118a6320497538b764542a419765233875ab08a4696a285790213016a84284035732657a672054a348a3438971798629610205174953548b94305760657412a748893276b6820a210135,
  0x32a75467954531a6722ba75461884948966538970a01120370a6132954865238a6450722985057678a7169a1931024343a89545237866812743a174356a28956729956180702403137a427369456027833279406565198348142b7689a1020157966345872a3685473b624a591588179579128a10324032a5746832706453740b592a5128a969138983761710520460a749b38657a16409a1753590827269328847621305436a851479235126a74129746a36748842a51869079021305543085b34650a1307196542a7822893a8671769210435385a10297646647a7a6369234375827805058901432152a41978063b645a456765a383257402897968014321576a2745b4260a537932a07546ba45389718964298102031547964813547180a503176498872260a7689253210543476931631875453168a71b23457a52996845792086024031a9473b46486501406a91535298a2470978867a221303546a85958716313657a372965412a3591a483720798014206,
  0x4685218796582a6174347926514573936a853207a801240961479418756257326a811273465a45982459a608790230314651324178955312674a1a2946536788965387a902023041695451683a1047506971a32547a287096859286213034406968478a0651734531690a32847942827a1692150535934315935861407409a653198727206428758a21406339659768447ab0362326740a56519843814370a87910221563408b53876204a62a3b594489145789163701678210532956826470b43a67549a750625175838149709268a941033213195628375414731682a152749365a49467568208902703134978a73155a738164421a7536594126986852a90701240331685a281476572a8361149365729576435927a9080230417839415b8631a2758b154a673294839367567908a502210438069468347605b70593a62b58a6298392741572103148379616187541473685a5921473b459486569208a70220318639415417891742635a63194572395973568708a6022041,
  0x8276383450642a7853520649a653a46894751a9382102017342a87165098b05192674a5757a6283702682a891310435495767b90582246a587332769045a5813142a08766910214374589673894a42867053276504b55819146823976a100123145a867092337b28065498a6536a439754140a98675870211238730a916452573b4a25759a638652816439378910024165843398704426075ab37456092659853a7a1783961021424671520a839875638413510a4063972779a32482104562750a98643176584a2bb374638652895165179a1002435a3820671496732654745a634948573175988601322063054a798212b3891540767a27646023a7956818931034252a418035796478546167a54853279153876a940132202803a714956758b169034ab37a65b02384754887191032263a95472860152b0164789426a675402578936817a41033255a4621807938b9130764245b6a7575a396297851601324838a621507944b19265087356518785346a8976012243,
  0xa5728391368563815a724293756a974861a48957690420137a231058694963265164192849257a870670820133540a3521867492b94658173586620a2aa70579195682104343a8243089645872b033249605aab871691271587694104253a67041690845b7314a716305659546a893774a82103227a847865268270a454290a5675251a1468396870491023137283a428543a56702254390a7657a99867318549461030126274a38279a478566235490748154761a819632100253765344837954852062743a069655b3976a218948a71003129241573680a3187054b62845765abb44198867a909713012352342a87165098064129b756a7754628370268a8291310a34535a6429087182b5916704b17a640234395bb7648789560532a1472603a15980b85926137324b658a175377860249610543279853798447865032942a03658591a167498503a671042129a47510ba03714855301ba4992582286a46857321036756429374823856744293750695185721639837a100214,
  0x874056a2193b549b806a926a743611a327956807481043255a957168434a635721123a74b95a18907449806978356032102a93667b8538472536115469a7b353ba0988620785249a0211043785264365658374a132415a978b7a908469a06594783012102297348945b768a46353297456156839057673082a8a490111023a25087619452987487534613b3949875b73906a840a601252124a5b87324326508732457906b8457976a9311a64510302873a5408695a3670424273ba9594873829a6176054810532168a7254685763408a427569039a83482ba9175946510302167a8297644326085724359706a815a9761481489321020356843a5437697654b2427369a59a85382a941757068100321697438536b95768a234257906b8213a714981a58571003249a28103674586577163657a45754832860a89a049012321819a240673556726a43675a853514980a98790816012324516a39708424198206b37576a59847521946a386970580b4321154387a69022b49037568b84753a647513a83809a9745012621,
  0x367954530768750642495ba6597a23846b2178a498102301475843569456a15716a36814807082906a79430123258a53246107991762732b443961129485aa65884973031250435a901678237861872a5461b91395437a8497a695043021280456a7218039b58209637167a483475b3499049a306a758560112285418279a603793801246b35ba27b542ba5539689478948170132603249871560a1b520694786a4571264a1537867890a932032514623943725656740a4293576a891431473875892100261579645639268ba5931248a56076a7379280845012341649369734451685a392342688077298a76051a0123456539127840a1598861416793256784a526583704321023159a84607167415874659234687a145659380322103984634750b42a5673760456595a847893261a87391020218659735985463a32591468328070a8370a27460121453a1850647929647627636513432871870850a5013249572a42569238a6542613695889077098067345011432,
  0x3a9652781047569653075640539726798a324a8210341658367804584602b49a0365a41572982173957896a10423194746582952764a274956a31689a35318927607518102304149a2806573579ba8a7253685754381046879064a021312748243853875644792530a6851a5938614277961030219733670546437a53270694a8a15798a2189856b36210420153b0168503867a4731590656594a876a942931721034257689347b25376b946530a5612837961287394510024152489543673827564576930a617932861943785100421574a3834756a5826432764905679a41316299a588710031226a9327964765a7691359a4670a8259388705401432178a445783426757951a56342078020a689456901233171042856a396308a5765140a8655729647392782104315639634b875862561a33425880407709a947150123264172a039856568776345426195489387675a9420123109163a72805415477852a432a528654962737968034110,
  0x1768753464316a85731a5697458794252463819203120648358623756a442937506a5841971634a75893102021369428678345766437250aa3997158169725843104021349250768248a6057523079b4a7513a14679868952102431276438629a8276054327649059597419146aa35887103012726814765b7216a589216a54713549398376a9230214063124671823704623170ab9561947a687939815852502304682b4868423706595a06324a4a279398637517859a104201565071b83175a440a51b79607249326987683a2210345864a572013963374089576248309716a241986857a1042356550973683017654b476150a925897864239718210432387658956436b2087352069746579a87a4351a9382102014821a976503468671476393582741586a958079014322649523874842705a625906437619783641789585a210203168743795384a4385653a749616954282613795a2011203a4019758627685b27a536586327464a1915897103024,
  0x481a3072569673675126a55975412a6009887401433275659764472a860563a5479232145886143a897103012235a1086749568685227a16132587a8799406301435261037a59482b2038741596a38716a68128904377565431202a31408675969525866451627581324079078a0132344591302a87653b746267142545279187060895013a349246817a50332b4801756641a832a9567429804870516233741a208965b15947068235a279a581671389607401534217a5342806936b92708546a2541857a96178079530136429413208765a76352763649641847853179058401322a03a59764182b43861279542a26098627503419a7861034b52a781034596479786265a14213287953876a84013250820a9465137374b9125064854a28958570a271798410323674352b6473520682463570a659a83284a79176895410230174a58643438a57374596021a15329728916675810302465845267374528b24b35769659a83287a96179404a102031,
  0x5a4326918776b281453925462904570987a7861651043237a4328091568b4125690379a898754a647317054801632276253814a09593b0814623244761b8ab949532691557887307aa603410762958a40617b03956381644a9327879283210545123a5794806983654375a4a57938954876a11670a894302122057342a1690861724a365246286587514994857032130543892587376a85443957669814a23214a97685100321756a47693426a8574963614280708280a5971401233514a2576908365b488327a1374648693b7a2785465903121098352701a64573806b4216b4a6b4941537986879a70530325129358207614a67367252165933587a987004586014392913480a5672753a82769628343759a870904160132452a531890764549636578476024a05776981a9418a31023257a9651240380b548913624765b0567409887a968ba7054a93212134a591068732719856b772a95372485360a896a0540314212a31807495697488634657a644275a18706a82039031125,
  0x23a08764195b74019568354626398535746a19a087104232416a30728596385a64295165497841253786a701342054a18620937b2410387962a65465356383754298984ba0112701a745602398670546052415690862198a137873321054714a8602539586345376736514310892589778221006425a3746908186b11276a19542524a63997736280543103146a90257857066583a73651541399238a776221008475218a943061256432614716536a9852178a57904732040751a8639282371b56091457691549b9284588746a33210968793b387650a64a57392492185962147857461032013a19208765495246964364184785317069058a01732284513a62079375287a61845625718a0498967501433212398756a04b78469052316526549314b5b29482388719760a31a0730371595407ba034159a6635972862897846152104323268a72443857625364a07658914271469789351030212319a054876763612794685337514887a6a095014232,
  0x7204561a9384b269476033697a1380a79a8547156453122046936784946a285261a439a5077009a5581746012332672a67489521a8395a1438198070a06597456301234224085617a39475037215a39a752390a98586842647613210235a841907679b68276b573a691354854a5a8419730312201a905436728b762384095564b3a39584948728677ba6259320110176145a2980383246318a54675238a5974765a764980123102875a6310944678941a3553a92824937378575686a0124107028513694a54b347a5846b055ab717681290948671023326a510274839374825634834b6759a98748a070665195a01212396a5312408786534b70a5692440a871765981a645910232364107a853927b83452109165879654929184587746a33120642a10975837948651341a65472839025908670136246a248071395831745092b5b6496a7369b55a93867874a843012120360a87941252b4017568954a26a7893274669710831042353264708a59161b5804729784a535a391a8b4a76451636387012920,
  0x5a72160839467415b164595143a4278a3a789875603212056a213084796793735ab5964831437528a67985260211403219406587a5697653276241353587218798260143404208367a591193b7068258457451962125049b089864aa3213703719685a425b682374911804a2b679553a4347578a62986203b106a413072958739284563514568a328759187a00132640426a9183757658705624590a485213708667933211043861a09752448736a30195458606892278693172150437465237916a25b9715645613a0839628804a97015342583a26071944786436a0956185140a7687283952104324a625819037128656751442a193564a97a89374268032510574652961367544721a4361590789030685789014232430812a67958657582464675a39a40719745863918100223456a302179889513b260737ba4679854217505906342161589024a7378564721669b373842109560a9801534215a932807466587309b2423671210245a9997a858bb104a5,
  0x4a6108275937638b4863739743529689875ba09a6544102112091a5802467378627a58966b843a41a32587a691090321454578106239a6173376461454596313879457a958b021280532a47861091b920643788465754156233b795163a92702148067a023514988354834140975348516a75677089210326472a3016859579636b23668213447a521987957830241a014609a7235820b8365947b3078a5614758944375b29928b62136107a34182690595464678347506328509a8576971a841022133a51208476976088341467913405986753762a421032564a213507894975a762965b639541427358878a64011320043a218975634b195267865617a3685417954838aa7490212033a268970541254109867b4b677a35a9824273598668540113205a61278903476281a35782465a47a19369087601432574a5263910853843867405193806491757972252103467846b6138728a159367428169307046a9075490123257594437654865157216365b12a807082907689012334,
  0x534806279a136487ba75876a435219698354a8795046302112054988695362a415436142815a607399075846a01232754698b7435628143519329415880774768a9650123201a927805634873565416734a4136598980367a7a581490221202a3486071597b5437346b5964a28569319042a798857601123038942a675012b0798615463b0a14755865383787691032426759476915724346359325846a807089086745012123546a0831972b48279610323a0875615465796247a81052435436801a7922b03489671ab037186545954726868b10432a5478ab27569480a36453760651298a76a974980543103221574a16278582a4674356436815aa59398077864390211207458326713754a5431a28561348077a669859301422094150a7638217426ab554627123896a9847067998a4010321358725436914817a572a936a91588070826946a40123354158273a609986b546914426153378541a988675701232031a9876450242b50971688b764368213124799865a957023140,
  0x865725740868a560443279a536a47684390b37a19810225169a37472864345ab28394621598063481807923a567a90211503721869a4054b2167b3a694a1750b64a902171b3882894790525ba0a6241385798591b746230b246735114a6a98583759862ba321400623894587274580a9235678153a487192619765100243263840a9571453876b10970b21a83564279438676a1045329a4203718650251768b34b874365219646b259982598077330aa149416082a5735716b7863a5936a3182945873a479651080212406289765382375604429375193571a8642159873100264534a1280769b346a7857360432950b7189a7951856104223436a697485278343a76392645170874853695901212047561a293085963856ba4376032904857491836a411022571275a87469785a45634a425b138807a4197668593032120685a16247b7ba4554763432b169980387a38754960211208a1502793641694278574625183462aa45976598807a103213016a8025743979b68157a3635491235687584768aa0491032120,
  0x936480a5127803721b5461b57260a45a09493169886b827323451042a608957317659837a4559331284ba4987674856a90302112020615a98347654398b70174a5b462ab997a3b8405a61659832172035960712a4886597674214534b8398759083a762954060231a15a3410287967648786164a63b48537a87059904a50321212415a63807975830b61945a61674a197428878a59025602433153248a9017649b346572a317a65965037a592869b874a23802114048675957264b34852661725aa84a3980790362a54789102113065a923945085263a4452370319847a817431572b891020661a4806379529642b45386526425a9987107988a674a05032131462953807a125b3106978a37731249a74862689050534219253178604a6357563692a49352784a896807101432572a31485609324b10986558765274537a93296087013421321a978506474b2068591685a56432874a586902a794703231138a526974011567082b49b05724a6310139a38846578a675432b102a379249806486a374537606517a39176a08554894103221,
  0x5421307a896689328635aa52396487b099763085521a401241727a130698541698186262534a458721987079a605034213265478a039154137b9608a269b52a12a95404986576870342139326081a547b681755867a25439893a37981726042945b3a021b60687459b358714a27364536860512a98779048059a64a30321123859615926b75a7832432636a989870474086052aa9430211150694785785049b6205b4a54041a90b678a98a937267168531323128a7503296411b64597b3865439408a92874a87060567a593032112763a361896284159342815630707a4907556980123426452a7b35158a4242514326a998070986709865740321137562387593764156329564388070740a26859301421a75494376548a21572365419a807082907658a401236358631407a2986975195a86942725438063976048501231a5469687535a271436325a6988070984907a465012312765a0132498985424572b429843b1987506877a566a090312134560a982731b1658932a8b7473939b6559488476765a04a3021120,
  0x239a80641757637626659832327a5187985a0901423423a984561077546862673134862712953988750321407326927983528619317636215a87a949568457041320196723817457246421791632845a498657589003213037682531763628721a4684123654a9885959700124302678354261287164319781325a67969795884501342052439b358743206ba5460517a948197868a93167051024322159a857611763596752183a60706a73a958049840432126473a49651724a65a7461832980790835078a62950231147468689517513a2755431a290830706a289675014234124a0735968875b2b478a542683598759a460a276910403121391a450386726753586a6825391a742887096905a102431465a4281369387a446a5438621098aa09790547658012213876962135785a6546235964808380707aa519401423247320a58961625b7b434651b3a456987507897986043a032112736a9597154845b87353249860280a724694a18a05739013216,
  0x2957672458276b414376816253aa36985891070431209410276853a67b3865b5493768b3643a59070a48175049a801221265a423196475a465a75438621039880a990747685012213587a72968541347912861a390876a389570654014232215842347547a8116975835146a57487669209031230431a80625799636a2a6958313741528757980601423443158792354831825a45196a6587a37694a876013902142017598648b942356b1496a598605890570674ab32872a40321138473541327867a34948256398a576460980a570123124a1230568798b253664497a5389605ba058649a10793874a013212734896a2105830b94586b3756165494187a2a931975687a31204021392076a584754682ab426168439a98728a490923b607035115479836210a51025968b3758645749651b80a01737398644932a12a8159645867296342ab496a253a085487173929657084a0211308973135649785245472331684524908b67a9376850211a024a806357915867376a5b79332164594987a388b6a205012140,
  0x9415827036a72ba857462519384a2a95408765986490703121383a146729054546181653259463731852987760312408697ab153956781a0b3371632a8195b95a419764238607582400424579213086ab786a6341496530845b89705a6073259847a903121254a12807693b76a7569629358195734049876018503421207863a46875b5430a81673479a25b03a548924861635799a2110b276986715826343a97326548a807097480594650123124a513762089627616b25463a89a17403a8895701543292a4342156734785a4276135a78939806286491013250462a7339784627865a53a1476849884315369907b5012120274853268539652784934756834b947a3298a065906a701112052369a0487176b84867539a4127853a53423629a987095a40211606a437538174b75a64531a60695a4b0a93987783956804012212217497b5387a35a396429635180704868a6507a940312124871025a693785615ab4ba4a823598756987093a7460403211247689261783a781561a7813246547a95259406013230,
  0x859032174a6653263a745460283249657418a878091023152a31905476864367827a62543943257b7a896501321091a023574865867675347960386159475a928a221014361a230749855795a62676951484827517a89600132435438120a79664365a67565243a4385a27987480132108a4210357696955472674965382784538786a401321054a81039762698765a674625392854738795800132146a99674b24b037647265065118a257a948b9a10487105323967315107b6434760b8746198ba2396054a2a109985385a720431298967314276a5736142816530708a690758449015232986275b57a417356128a14353a90748963078601542239756944875a5471939265488070a69063857101423298786594257653617382654a80709649073851014232844365158263435673265489807097670984a50132127469b96781b4a671994268a15380796530857a01432278423561367a297621423685a0a7504895989b706012314,
  0x241786593a3b95624871641b780a5753b348979295826642130a034a187095628152076b94573a643a464371596b8501a701232831a589706424912b0758668a7654835417976a8919503021432154a02769832b5678462a73549682875014a65a9870940312135731402a968693a48167632a758132470905670132549a321087456576868744a614a27854398709560920312132a481096753675526867235a47853287860a490132148a1429507634291b360577558a75487462168a019423865a1729043372b09156447253b48593574929860aa8701213625a930761485966a823562484827517905079601324326a140859734692a486243652798358706704a013512563938561583244796536284958079270a6a7801213467314a95082b72494b16a721a638245a6518537987012403153a2964087487642873571269631548175969503140201532a7489675835434097586140a47672398652103129518203674a46b56a845a46253938549198792806011237,
  0x247190653a8649176821968294342713a8759b47603125053a820167948679276865914a497531987086a20503412392734065a81132b4068755691856a7521936a2978073403412993512806a744732754b7936548a4371589065a16901223883542a7096114632075b9678295213881547a647694050b123864a2467388276457a435168a079a268973055901234157a3756344278a5a336a1425807892697809560123413a51268097475b682a685649a3741580499018563021327621837a9405217367543521536a87415219887043260431a2978605615224877342516318a349657980312405739754835837a362426835180709a470986620121455643b1739276155434329856039860828905770a4a21036892571a415473b268905b87642a39614135796902a857214308312a97864055b8201976476a8a4645147513a8659829703132031592a708465962683a69365443715870990581a7014232321a8705496b4219670856754568b37452964a98208a7012331,
  0x74835413728646713543812a7090a2609894670123554516903a78287569476a356293835194a371498a786050224015974734613657a5421a42a81358078976986520124305a356484a6125476236295a4807078980937560142313624945681418525721632145a6769897378a5012340815933548b1678423917823964159b7826762a041350726833657984a717319628315a6956a958842701234061a304725895814764a7654285a61875190a8ab93706203231438a10627549647914a73b6435268a98757a0889a3056202131451a9306472886717a4665a1321275a4987809096503241394517a863026283705b415170764652a4b89813627a3a9453281905a36419280797618762549127451a4b3089a5498658317a202b3607645435765621447a5b328b46a80783675998201231045a91762038153208679b8a974ba165379854986a107202413573a2637485a623276432158a0798748a5905960124319672867955376a4a53628451807704053946a8012123,
  0x829a105473666a5b67432598285473879a86900143213927143175838a5624719628a18a5967485367904213036984237126b4815634a2563a82985937487a6075901421078b76458574253a42462135a0797a489630689015231745935948a6252a4948913650796748723068a0123517384867596a15857264435892607929873056a0123149837546538643427a498136208a087690559730142214219549286574611659383165497278637580a0312407685735b95684675232594618070948092467a0123138642735645743643a79362148a80796958a573012210305416a972875425644726a3260985897a817951061023347549153249148679271548165327a63867a508031240765947536576344369a385146a8079289345780122102a31740968565b17826758529639153a2076704490312a87975493726355936a34819528048036072a76801524183697592763835827a4219565614a77694a5818902021430,
  0x91432a0685758376a5076306a51987742925864210413216a97048357456a3784347525826149265698701210301532a7849675835434097586410a47672396852103127a3128640956528951874472653986542a743a9786012103921a3057648762a6817a63245942517a7680530132499a18270643565b744657254a6383574906871801322958a13027469793a5716945862a2741588786540133206573561762a454769839542a0398902085677801421356247082934b765426750651815a72813aa096974810432387635873b7547265948315b20854a60928794a01236117a38625049844a2631359224615a8a779168750321409731426508a3656945a52639839572948770860143214a7208361595b7485633a943859a198759706762b04280231142a45109873646258756294a3437582780504a90163216843127a095264277642568a832574a68970830143518a921054763667857a68543943257879a28960014321,
  0x1a563079482867b985734436941235aa7568979354086021210341a98076526584613a96413b7514a304687907890123252a78106459384768764635149457a328709a6a085012321851230a76947626a27634859492578870690130132546572287633761854242389567089069a9805740142132034a8615971039b764588a626192a02178435879653241024a380756917943376a6546197514328690880a5701234252a631849073b9420786167a9318759764386ba540532212170846953ab65938047102763a84515a81ba287579629363241b09825a16043756b2307841729675389267980560154328213506a74956276512a651432487a87080963014352184a23076956753652aa795467354a1068987809402112357a31024698873856469256a4785298706701501332486947274834857626973a0184515a923616578910034240692a38751b01798263512586734aab5486b9731075698232401a784a4865354361297569325486086072890579011243,
  0x2689757684834714716a2681435794a53950860312207853446782175b3563a4831245a3a7940885697960212108539781934a55236a385496280764a7a6057480123212138a0954768561a36962134a417835870786a09203251451948749253831287a47359656832b687476b30a590214107483541342a656793483912a7090a26098865701235426a9318540776a785261743856282174965938031240431a20967586736a2a685139357841870209560142345a3286954261a37659865423807479060a9578014132785429768542613a517839142507078686039a01532467583957672a4567a5832164704a2568a89093014321984643179475a17295681423078020695765a8012334784965734428a69763485162075076903495a8012321834170659a2264b72874aa368352a64539947678890350112105269a45936361a75934368152907880797a036854012421a538681b546852576325498680794a7a306749012321,
  0x9813207546a87667a5a56241584587317692940132305a13240987663265725a265481a54197687a940132302a958764103b4036185794265a2a944520978a7185103236727265354361297569325486084a6078890579013124264957358a7476a453425198a820779368605a0142319532813475285236a362498580774a8a606749012531243a569078136a4697934568287134070585690143226a413875029386517626458aa2917894958076014332625499186572657844521978658743a743983123021602697438927515136b441375a54a37847a5168908690132204927a84285365634b139b15665873734a6a5790849011220529634b327984715b35317a486947648b83569075a0112206493541485a25671a423185a07708062998756012334965897186574562433865a420720a09a3867590142315816302947a67183b4157a63a4b6985984507873a3695b14022210a96354b80294365a2253607567298127198538647a103041,
  0x476554152b6436a17946152348a80770956a89012332216a5079348b761a37a46153971482a868060594703251278563437852174a5367438215a4984665a8297012310925347a10683b5748765a346516a84287946839705a93021210384a26971058654b43ba6594516327058ba87069847a90123215a143068792864412768913a452a7887050695013234349051827a68b92674105573635a3970b4759816891042236753954b7678536432764061819533219aa88721002549231408675a683746175632975813240990587013264947628365773856a24765059a6815129847138910043293a6478502143b01265876a529280437826814a79310463565792356298374654276509851917129847836a10023493a61758402b527084631517ab6195843898660a7b95402173263517a2480949872815a641296328654a57657914801230342037186a955973863a43495652648094a877151681002235823476109a624893157491a652986541a54397286012703,
  0x61324a9580742879876a55a4963981546a6537924801210392a031684572678567849357024865938a791251961002434a362718095365825867347265382154aa74997486012103735210a8946268b62a536794893613754288094a30112751438560a92734b2795086655b6796245331479b8789a40211034a728690531b93102678523475a4a96583754298834a60121701a328756094762854316752476183954a6197580421038536774943a7584276508655189a12986a744121030232a19370586458727654625318541720a70969801432351a830726946675a97624531458172780065980143238308175636571a47056365224895793a46284972103016859a5847393b751657916463229a81a2476785201430725635319464756126427392a87594608a5984701231058273a23967463854142196a3898474b6756a029850112308a76943b565874a461a93a16948879315678a405302122026978257841745a56243843195247a37865069031210,
  0x1375954786362a78434256ba58972639813675a0421106724945793381765364714296387896185405a03122056249323578643156a64a2953b9a72479837068a54011210682a772546416732974584315623a6759840890132103805a69742185b420b564b482a937817b16790a86510433246187275391867551769938245174a5394a0860312203247a46793461525326432a186977a598a864501231039485539844621a3a57428165a3984657a72960123108426639745748a61734268a507700598a5961301234271645a29083862b94765295432516ab74a388749560132103289779652524a157a3625149980480470696a35801172341a23758609651746a775614358281745928460331203a714028569694678169285a3751287a5960730142343541709268a5648731656493359148768a507901423258645629884b31397652364a8597870057a693011224250386179a4677238a4267554920869281b5678159104033,
  0x785465471633756417261b9498539608a9523a701224075389453b68821456345196a27946980737a4150123207294343675114286a431597a8957a896358407601232065409485615481a60697158872720a32564a97821034358562434836a35746326485187090740987659013122572384361b52683715239657a947294a5867a9806301421048253a2476583614b55362796495917289a3a0784601321036489986714218612549583164aa645a7972850123308a7253146092715675618629318594a894a637825704213065493279553a1445148259618709076068378a0142235439562974a7353a457325864179784096368a011220846013527a9755236a7a5044a69523789641897618104023314a260597879386a761a04058631594239765221403886a3521740993476185a4651944892651776289a580123035a6320741899768364170a494951806564825a72103236214984569752647a425976183679547a383852302110,
  0x5136a28709463864629a4951a3932751877806013245520a873149634b0169782656a9482529457368285710430134a5269170854877540379613806194753982252103464a157286903625785b71824397563892641949648701203538147687245b4517633269754165179a9a3456838902120047895415638a7291435482916380a09460787601232559843685b6585427a694281635070798907361012324568367139457523976138219568070746098a50123241a243608579546246135aa56821127945798987460321303126a874509542860179b2b579584311279430749865803aa163a5827160944b601597826720a2a4939487568267110343532a59760148b5782a3184429753138a1924805496539a017206214a308697556357632751428639275148876901320463a501728945b824197036254726403993847586861023518973985180617504561b5954a22763a78a24096213043485376523b611367a4a1967498324697218a5a8095014230,
  0x367416438585a742593a4382159a5939807a6786402112064a26275b37654a79262831a6580707389983101424543190678a52169b7694627355b341267481087a98a90303214547a3634594675271a3638269458070748a98610123254a9853271068b032769515b46534a43695ab8298746829a72031105a18203679441637465237a4196353875417a65890212809713425a806645336307955081a69726879a8312104425a96230148779068647a536130581a475697958210342328918627538157125764924915835aa6796480412039713425a80674533a30795508196a7268769281210443476a37589576814621a533285691807480576401229335a29160478543a4691756345683178234aa6975902128005162a743986489b64635907380914a757482162103257a24103856964927897564a36a98142735886954701132014a9203578635b978062469247131856215a837986a9302154051a2347908636b625731a3465928a194780867014325,
  0x6a54749670b4ba58037602b5458613a5783a387996102214576a4437914761503a06154995620587227688a210334875638b9744875673624512654138a9524a0986a701123034128a7590665418a7b942657ab95a1634a563198894702123023918406a7575863764536274a28549369042a9988751011230549a238610786748a60541405198357a73292582106343146a02957869853706951438510a25467396872140329a5823041675476670679149516035788329958210432734576187651362754b423165909508980786a01422361324805a797343907156439564082a26968271b1405381a5390246735455036174436a809287887921521403686273412765314732796412631589a799588650132042349185670a7842a8057ba932342068b8716719644105523197646495674a7462135923845a08a10987987603032125478654176851342967552618344a880a9367590123208492703a561596a65247a4a615331984598798046023127,
  0x875289635572184675a213259168793038a7690124040759132a8648b254804607392325048a77867a14961923511a9328547066b94378052a6765889727461958014323740a1329685856958a46753923294806a9746158141003271765487386743946253a1238469a74587598906a1032120781264768383a569273a41563a8807b72a614955903214078941647b8786546239a4325169980387b35a765402112053194670a821846789462735a83415675012a5986a9b30321409a5102783641268714546a2948369528759a659870a410323103421975a0860b647208a793b20b9468470594829572b1581a1a3751a6b3678245682a3725b961986058349a742a49758021310526a8b4785334670a5726a034418659a871099654710221379871935638742a537134219688073a968546401522087a545b3696843451926413658298077a869a4571022130578a361947585927a41428163507689073a6590123244a185267309390b71852685b4675a436952983968a32a4412170b0,
  0x2a4809763513195b048766693306a4817827259214053042a975168389b4127536a650a26543205681849971024377249364352382657429375068911a7146876938100425a738512918745318741962573a68454a8365a70996023201931874065a2b640852137675390653851a2679821403450a4321896714983b27064697110b240a99b23455a5a80815618a98753786135132b69362954108a348a775960212404a1207589638713546556327a4316984a87398a7951060212403a159207486b710682954765a406935817726852130344a052769831b6901725837257a260438a5685917961024342467543952652873247a590695a7181846391871004328247953682382657429375066187951483759631004216a9218573048415230b9756395887a764316890152428687164543879327a4142815937067a69055980142235948467b35a34296531362845a7738908759460121202a547186903569430b87147a36258972468675014253,
  0x37198645327b5a138412a94563997416894765805a021203845064376545761030675149b8722a49851627a2103832138a05967456387276962434327588709680501324142a539687013b8917605256798457a274685980143236357894578628b24392561749860570414a7a0969285a021133601237945a89b507454b654396738b9aa7022b66725a894121130883642798573443627a654713b908a394729aa5869086101152065a93524984b386a31b2a7569860595877084a6397431021120657494605a8754043270a566521a78136aa92978841032318753613769841542a69473652a48a53908a968590724702130145283a94b843685135129a7498605a4877039b637a6590121207a6854769b4345b339472165589a634812a698395077a021120a956187359467b514830776492826b943239a7304288a55a201610840a37925616b430985a654379636982275aa9148278b5a42103103768929754b8526381234915676ba3845b72a285a793601140049657a5b243943a71b3925a74186507a8386978695403021201,
  0x349a10265784697a624b8956295843876579400132316a3180975245487b3701964586068922768a931210543465389701a203196b27854716495849aa32728b4a61976582153001876302a9544769546392984a47582187608076a5032311320a91567844b98675102562758632705a7a994168103423952376b843437651346275ba8650a97583a48197604a90121204a6739572643648531765a2ba54a398079036285478910211a00642a837591869424179736a534860b7860b7a05859a4b1232137a1849260587501b49266a14594693875922ab758a8617323410097a526803416048b32175548359b4386745a7a92629ba8672031107513a0849626596a257a68a43725488757960101433268785342427586542397062967138964198755410203142873890545287a547306a26a1238996841076945710523158a3493654854a607374026a56138a89176b935709102241968473566528733a9765025812418318467a5791030425393724828657445a32706685149a2891747865102031,
  0x9812307564a638b75a459346736ba44a285187a9226908752011305746651388765412a23685a1a73807a820699401425342513078a96679287654ba5439682a07998630a5451370184217a489982635451436784376ba845630a593826979705b1ab021120567a3815638429458167b37a3b908a49a47a47922058b6650213017265a89b538176b8453762860518204a0a4b99a5674970321319657a152984768b44327659035878a940463aa58376090211214759496786585234648265310709a3706a958401232172645745b157a4239a165a4389807098480695673032121648a8562b385573622468951807a3670a99573014241793869743468523a63821695807074508a695101232448729a11b36589468351765b92845a0a5193a6749806473b03221054610a29738b836175a537a4386245a4987649893760502121035a69704128b901862574474851350847982766213053941a3857602b248170563a8969547126349a870153428a319054762653677a625439432578798a8960013421,
  0x485792b625484a4721a35b8605859a2130967b0a976840312138527944876596a43976521350b8098751436709a68a4b012213463257a647b0536533b17a41a2934885a90771b98a9165861020427258a847254563794224563a998070a71a0965864031213548762ab37548242736695a38a5b0642a3928907a39146780111504562318a907367089a739b54a9846545872a6728235194a6210130739548a8762b593456a47659b106a382a3049a4185377698021120410653789a282b796013554ab764152aba83786123985907326410985a6452639b634a496125373a08548717ba3975608490211203876135629782567234a31864a24908b74a5697850211302a41036975837645857b63a934a85964987a628712a040121304796456895784675921382645a807029063785012143a743949758785564a2465832a80790832071a65960231417436659287812697154316a90830707928655a0142439341205867a6754789668254919743887063905a1024231012958743a654187369b20a67694582a47369312a9818557324100,
  0x76849416758752431657539246a9165829740803213054a8926730184b517564924b3956aba5808a9987024760312136748258b7946a54531679a03659498372987a068501a40122135178697562857246394865321807064a9a730a89403121521a9583046784639547b53345618ba908092679a872a50123415642135848a5672a49143598a980707a2896074650321136293a1725934652976a328315649871868450704312065a9748175a78513267a982453182436995608032140351a67395b6b874193657205398a7948560724a984a0602121365839915843975a342543862107a880639074769a0122155462861255342197b2659a310877a379880a560142342a3498506716872695a68139217582404990687a50342138465a579b834765430563a9430a9812a90738a9627680745021112844568358343267513265498807097670a94a501321217648975b4453614925a7698605729a8a406b08539a3703211249735413a7423975656284398a778460980a65012312,
  0x4a5975b97353871464307ab0962a48a759318306b05a69840122124657988b637a454512b3768605092a4186937705aa984032112401a6331564a53543261b9806319870562087957aab9872b4b2567986594865972a61148592a9807a08203a67445032113762380a195481b90b54597641486547a1936237a953886a7320120a8345345876251276ab476ab3ab68599487320965921047a0211305642873910a3b84517a31a67b98465423a7a6892572641592100305874975678156526b39a36824a14908b34a73678501212073a2015869496845a57623493689451498783a7a37605021120734515a381932175a3285a49084760809679650142329643681583432a79632654898070974705a68501231259464795a36742a1563362845a807989685741012320789263487412619265745381462488795679500321308751a26409375aa92142563973915468807786015324849569781754371292851a360707306a296a580143242746853698542457974653218b6a85a93298a07290647011130,
  0x1874278514a27573164223864917a656995408032130749b755674a7462531123845a980409875980a66303121259732b67545b437a673096a06851a9a9b87390482a068135021412635417468a56291a4423168a0397080897567501423287694b583637a443269751906a898075a63042583479a021112688654945853279a4428163507079a907356810142328667b5175a23a6195583162a3a90748962074801542396796344765267943342158a80706880a559710142325497a59687344036871763b28a254634a2932908b5a7918621015043786149565183673971542a168985376492a075908a302214054781b3578552176a9486235a8070a469a73068940321127624846a6196314ba32a6891578079752085a901234367a9843784a653429375619a603370a9501874589864b012212549862b356547a9622861a358070730a978651014324142a3798056b896259564a43b58627a0504986279a4710231317548247576a142135974329856158498669a07013230,
  0x3a9576021487b10425689356380643851a7697221503443a08129756b392685107862b926a47503387a816210543458462832565462702a37659446981519748a18710033210657a9843283407526b9475a6081381582676721503402a671985344295b168737567439523a4b2a94860658b27a031b10435086a2971b089126735a6942346a4b7375891586104320957a8475693586105047a13669a87260319478521043227879348237a942637553918627436a5086859014210640934683b358760a03196454898729745857a6210132487951347952a179715643362958178956862a01240347924357b5327a4a76923328146580786698340121054578297483531873a627512981546a768a96590124036798796533585379426286154980796482075a01421352a89461703b4036291873927634657850428186a91043258305a4167922b04957136a624a84632390856189871043254076a295138510862b973654948513b07457866214032,
  0x342a16087597645567a9654813745280a498206970123319a41230658747b2767a6986543a437158906591a40123282a613874059148960b57328959563422154b81046916a0377281a4506789325b978203467604164398516852792140530842136a5975b98724136666041407953278298a140534a1320658977685564a8965423741589760a1a90302143248a69250173b30167589236485130a7457299682160435764a864b2a35512a446a15238070497b8769095803121365243265837454692265149a80778989a307560142132593108476a86546b421565942837a542987a3769012130925043a178637b08261547690259752b98ab1847631054231a748609532395287b0645864a336a843715970a541970162284768376242a7803725a69465a9145886149158710303261a389504724912b075836364a6b8374159846891950a0271327984a43581357610504169a798722a096587253210463043a812579635b2689147a62092684740338a87162105435,
  0xa976598a765297346432186a0796848a5305720142317629763482a65a21794435896207869873055a012314a247683538a327596498136a03808769055974014221416922647313a46725315321649a8785a785060312406948457865a846953723281465807a7623a45901231025476462537a854316b2231654aa1698779508031240149326a870552265a7181256a4571390a7098968403412346a247586567439675a3281465807795a398340122108a123605794465146953aa561492174859787a206031238366375872a5496372398146a90480a30625789015241563756854342697352891356089a690380727a014421653a54637296a742554618a9a089828793046701235168477285654347a9362236198480069875095701421394157036a82b8671175b67945a4321b69835498a657040223016492496533255621934436852a8078973a85760124101a38907264595785b967a62543948715287a18496031320,
  0x3a865b2475a94ab561436215a803598070782976902411362b258936b573962426914a8807943875a075601342143976596875242816a17234a56898a947156270894023301839456482675356a7294271563287a74956384a02311051976493875114276a63714a59845a9486563208970223015751446b1a7235641342859a8050987086697201423373525843785446397a582a196357a80627860901231475281465721a3243157a168594258a3698970603124074684854685a527a346832165a903876599472012310678519836447856762154a13584a2a3540997967802230197128a3450656682957638164599713454898703221074a4715858a173129745243a581a7639568629012340145a617ba57573a62142a51388070896467890925032413379546b27a2942576143821a980359807057669a80214138395652365597163a2385a6980747890237a64014b21853a2069741b6866751b24586293145a8987937a5023140,
  0x381296705a45b142068974b5739954871ba083869761501243226453842652867a04a36579215a5399714818671004326a36987435a692a637528654318b79040723890141254293738679127185aa9315642583647a732509601240863218582937541376a24956738248a639a75865041201748637b6462a57a69324a651280789859307a50123145836637548a259641a3425968b077a897206590123146873532964735876953243284651988970657a01120430a45761892b7463a8342607982905637a8171586410452345839873547a5436972362814a807728a6064901231576598956844827679146523182546a543aa89701210384794873647652679b339216848076a89a0412012355256378190a45683a3687325740a4620958297187561021435142803a976467769a51685b43472135825a890132409484568326315732564a1468539a578717920603214087874634637a932657434816527852a5906839014210,
  0x4573457394573694232681958079867a80564a0123217512493a08684692a3279465b85694a57867041985a730132105827986542327695498351a2704a960308657901241378593287654279651a34356982088607079a5401413254684395642b7965456841230708276058a7a901231345983716a026b51028379b474946a4a5827867680a9530312514a23167089539b7106582b5a78529952348703869764a0214316a25b61534275236a46a59320787a97598084601231465294875642a56392326518a8079787a9506430123141842a967305265327156aa1596837415269847043120573929653a282359a563219807897478a6065201431448a5659844a5523763485129798807967206a30123143854a062791562276365983a4351798708a065013244692932856582374296570351a97841a14678569103042632719435875a317645127639a8124697858965041203748534274576302365794a15a6871391848a659103022,
  0x6a562937a358a49532632846519487397065870141204839675294682568739437512688774a96a525402311087495567437462a5382351a409270a058968670143219421a3806574b6378546937189264b37940768598a0a202315121a4903567857591636985314a2857820670a90143247329715435863426751983512a5770a696089401432846897468258746263719b39268544a735908570131027a0341259688673508963a752248650a3587967139104412843679712946361a4139675a55492298775688a01301324074a85417285471963423619a078060689a5752012334684227986656a21343425ba9079788593706a501423187495984787629534348516208a07690347a650123216739586259387745963253264b89a4980773548a6011210872547653243532147a92158346856a93690870142106485541528376912a94815a3a7880679205679012334376a22967543b375216a8214a3675969088758934014210,
  0x568373695476539a5736482349510a068709870112242643781509a5334a589a306754256809a81687671410422362598576813127649176538391546a24aa84970125033a14867509254623745976254331289657a846a978012103541328a609776289857342765a968154275139a4860421032a40931867567548750b3a6059726549834a41798610212375a134028966456794512684537591246a77980132302a3914865077845762617a31862825749659380312405283427984a3587297156345681276a8173a69503412026537958625137a41a256736a4763497a51098201324058928796445306b234960a556849716a19753704a8102321797b96565854261734935628078a327896054a01423156697b34785436972326915a8077a88a25064901423176a524834a63573926570468181357971385a9610402289386757585976432482516a07402609a37984015231688b6344ab5624793325816a807a7979860552014231,
  0x203a47815967513b64908649643586287215987734b35120542a786434155679132541a9807a846a098756012323125a34970862657b46b719642b38459a5685142973083120384a20697518955a2a65812437a548870066930142379320841675a74285636597358641a99818375631020429813206457a6522627946819375a41879a60830145329a9617055406870745913669253a87298367542210314341a20698757b61655a92615848513a8707a46094021332814a20675397638a267a651837584187004965014232658913465875487169165437a4a7892521739642013208143206a57992445627a28954578938706081601323465794732854a6763259407125a489719866831510403236598841976358762437591625a876230985a430121042748a18795581477425a61391654846658a2790123034561a782903637898475b7149a39285464265a65870121039510728643a5304473097643618599587752218210346,
  0x35a27681904546267a49472563b31945a85826a8790121033a75108964254345661293a468a9337a4258596780211702a45103879665b384652a3742938137542880a495012176541a379086216b27a7624a9551863244a948a75581097023130462a6184a657614a33258a418070847059679501233237941862274a6967254a53214a6739465895780123103a914206857578756186452395217a04709896014323958a679648345562a47943a9652871b48367059a3021210841a29367057965b55ba74694829136874a38570a29840132106483947163b5936a4223516a4980780460775a958012321341a706985278652437b95589163480497a935a4680a70123217846373695548237154a3125489a4a6657928701213072045861a3942b614606194a13920a8792788755645313209a6257348014b3653754a579361954a871a88670a694302122014029687a3547602b271b47a431a089a8796891564531320814a90627536797a6a65913437a54170085986014223,
  0x46581473714632631579138246558a9a89607403122037a4716837286a39574626815a3954652a84970123109786345427863645573164a24a1b38969357a0578902121097564487565475216439382164a779a38920580132104825797485387271564a5861432746539a60890131203827a45793428573164232164897a67a659485012130632897814b4282415a733896542a5965779486012130657373869451563719a342a8519887090a75640142323a9416857024986356420a53560a85771679a984131024326a36284a865374593a6236495109870709358701212442783174955a1477235a61381654a46588a2790126033491568270a4278535ab21a47338965428657894960121032a7041389654596587369204a9426853277567194810201365293629473586945237a2369451a5709878630112407432a18509658536a8942067a4698503877176591410422379468917834287a537269436815428a45a5697012103,
  0x5467329782653b4542135b7665a7469391a7a08849013120953747953a523764a365189270079608485a16012432573697145157291a34236859870098a70685640124231857235197827527614a3412a567696a3894580421302a3976510484765185b1a976531246b8763987495a03212058a346920718176b35b7316912694855a4588469730321203a56827a756343527693268451798740a9365801412056482769545156a1374432856179a82083967a014320847013256a9276585a62043423695879784817a15610420369482758942658459214674132658aa717a65901230318293a341857435786947365211a2a753697698052104423798961872482637394726515a67259835869013104152a4790368670503a6517310b5896579827621432104246837432765a815363417269a95297367885a90112044178546313a85761253423854a14576a7960980321208465697514763459154961a30470082aa59768012332,
  0x6258354718321874647326912186459a786974012035467854738a65a427936569142a7030926087910123451324a6085796465467351a518361259437989874a03221065241380a79478764369504825903b5774911b6a65102238935a1268074568a76b47602345098685779a91281510323446a2107985362a78276168513a3527498796450124308593749685461703a03571695248727208a916821053457a43634857b527a6844270693b35a479398619685102210657487639543b817592a7354598143680348791a901220646a27890135853321874a46375915961a8490b473579801220642a91078563687516521794268352357488760012394a85829751a765184297165354397384068697a4012320543874298617a31864397215659867403aa97540132025278944b31975237a421a946536a8799486576285a01210354398742176568273a94375621853a261798596023104263798412b573745354671b26594297a58a9a86043013210,
  0x36852a197474475a305714365109828793286521304636897195138634a178561a275493a658248652a09702401384152a973062523513057243091289a6786a75861304416479b467a351176492a893216407a5084298870603213559735427813556374213961a828a740a986956012340459a0276831176b8314623a748391658759097698044a0322159a53142078665630b537604298546a857a31a9789310242198561a30724547ba4647602325408a857961a97895103231352986428715381647a29761532460583495a47097a610132089168523a70464354630195409536a72687a815921304243612059a87658a56573a90136084a574397968213042312877861428763275164932645a15b96a975804120347293565271468462795334865928077a96851012403602513a49787487a65469a503328604a857945189610221331a254098766827a337b62116a458714a829a59750214035a124967038626872793485169832751769804012345,
  0x954565a84362432795636b15248077867a98a10142305a0369834671053401965a5625a272737a9819821043447657955461243759a6328945a80789a023781012436506a12384794678b4a9a704462093857a3576196851022317a45384141786351752a93a82546198764a097658021230a674953848615037590671a369820487225815a21063487943896487516a73624a12654a38a95274098657011230345a80691725735682a46a279391283565317a88b076902140458736453806842765a332704a6995a9876489175041022319658782751637425861a937415692845698a9730140324519a62730886438130576430516a259768975421304278965247651876b435a534a1697469583801a7401302274396591276a23164759a76532184588689570a0130422349757a16844239571386514a097067802689014253472978654283423597136584a280708706a96501241334751620a8947a867349306329604885784716591b102253,
  0x59450786048371a569351a47538870a497616842103228536958735a62478429375069617191684258a7100324877513278a41493756a9681325808a46902596014237952a17308463b7a454a790342890657168a657958110422373987645a346432567a34869217986207598450123109a301254876673760449a6538654927714a9328819103205752983157213a846597323268951793087a6560124046a251730849734b7354975603328406a78669a1984102251184676467238a5764a29983a15478a142598906750321305948654850714840316a9536a27a482772b51092103368a924657435a65b1467a4196352807289765b984103231064a716b372b46947256a43861595803879357a8940212104a310672985165b63426a15959384a69871475987043a03221092450a7638154687a543a92643621a898756989250a47023110985a749567457621a83742b56198605834aa36b349789021210563298237593546217829617453a64878709165014032,
  0x8547923b4718235b3542617998605a92870936635a78a012140978465710376513465190ba5872240988a529672103434706219835a78563561a854379634a299a8ba286472907452130106a79417683a863715417254b3a896339454982b75a1860212009a6438935b5236874a492516a383b67485864297a795101120048659a795445a2768134671a59865980332078a694b370212014a956383754128671a34651273a904954790868185a7601232067542382548a766235490754981747618912a63100523a8530791847563010a917b65246857648235a972104327695a5423b865a7442937506861178143679248100325568361450a6831304716955a687227983592a07213044a5663279854a607239270456a8a25979643881750910243135a476287358b2457213a634861520898179a7965021340526873763857644293750668a981b714239183a100524895307b6a046517894a1630584658789763215a210432746522834a2673856742590a159543981671678100432,
  0x4a231685079627b4496326588327459a07a6810123543a549546054367a08326097a46138a981278755296102341495397542a73864237560a6895817319468215710304241a38029765686522471651437b54a8796a80901343263845738b574a6246357096851a97282194746510203158a21796043625362965864a352784a9788071012435764854658531406730957641a8728270426159821039386394a643175534268a71927465397597815a9608402203125a310784696a2786573624548753279050968014321945a103276867a526749465328457387958960014321421a80395767876426596243472953870956080123419a858147b6182654a35492613a3964075976a59884107021203a56439935765827a434237159b085a94a774a3869086101122063849785246523a84734976a5245a1390876a829075960213016574354b4a28573b3142795a986058b47703a963a968102112047536a57266573a421142a673948a339089868950725b021401,
  0x1723089a64575b858632a543976a69a3798162b94a24580702311072a450968316576826628193382749877a94050124354638735548264365a36284518070982709569301241724a819067536a52659b52439734582a6879780014321746a0928351156725a835a4248629875a486096779a040233118a30927415696546769475485627387811523a9104023275031a6489566b8a37309a25864a584771269017510b42343702961a58657a6550691381a47a30678227492130454a7939584a8725363426a75186505719839ba78a6044302112068234a454386572132456ab78650a79583a19b7240986012130496785572684b56a31765a49a54a3980780326a2478910213104270936185a56675a83504b24865a87179921706941034234319a07286566a512574645a35814287879609013432697457b235864a542397062867139864189755410203115a47692803459b138746b36974658245a90719ba687513a0322104a05172689386b3508675a442836574a8191657a49102230,
  0x9706312a85445a0656a9743423508a179877698615104223759386021a448367a47350ab6286594a5921987b39276845201310659a891778b975a342543862108348063907476ba01252183a920761546a1276b652a4838457a8768950901342372196848423681149ab526986058a0570614a537b92a403213784635347a2563472a482a931a8990760987556012341815a4753648362ba49ba26355a063487173949786085902121038741856735a4547239a31864524908b67a2679850213103278936516825527964324315a67a98951864704123053788725433279564a8516390742690380967801452140561827a93596873560424308ba57ba99571168461024325416a78032998730b68396457259b44325818a6a7926754a201310325a479860156b864a573b9274693848b373298076545aa901211065946595348627945842163a073070869758a10142231a36042578954668543ba7429a358875879a0a36961040321216584a619783a443a6254386210a89709890547657012321,
  0x4235654263423675a386542180709767089985013241967468453170683097514a68587282704264919215033a763986bb287563a376124b9485153943947a908076a5021120695b5768a429a5432649365ba08710268987759040312136a45b33a6745b24271563a098564583099830b687a194012217137469894a8367513971562415a683476492a0759088a02213037498548ab337a4961548613aa08709266598027501234143285725a8743b5416b37204a86987037602859a19a650132141625743890a0605a827176a5b43869ab438826a3179279b1325410a6398345767628ba541459ba3a18b599487920637835047602112067924135a08b53a65b43a4657984652b97a8734917269281210300306a14259787364b2a70448905365761a38765918a104223305a267184975b833970489203561754a88631679a10524227491a50638685a49a705382504a85717997638691104b23352947464587632a9312a576306a5789247699a815804012130567398731865254673a132854964908b67a732a85012140,
  0x765238b5876423425176a362459880779968540121033410275a98676865b4b9570a3a865917563278221404396287791341867251243692386951488657950012403342a906817565a7346516598434a2537827869014320914a80726536654a795663419545a7318289870143206a137894246178a367391a54854959812498a07660537032120986584862574a1437659236148594757196208032130681785587639627145436285a0a3704985799a406023121417578163a745471265a23854917982569640803213098a8435653b762a486a13944b1056912a73598a38957760112040272894648657a21941763a2a8056025973a948986b05740312133255238a7134271a5489152370a09660875968014234593864856a54297633691528807097270a685101424373945645b84530a8761293a7268ab095498b798a61722456210130765a874b5361b4a8472a569139806a9458a3425896773021120734867732864154623ab31854964908b67a537985021120,
  0x640974634538160ba0916745583872748599aa6210132764935972483248175664315a79a285a698576401103236578958327ba2186534974153628469a979673805011042624654785623362154b523689470908907587a0142134258673641a2768721964338645a25a9578719012403043a29517868b6ab0764a136851045972269387214503763a657573a44325796386452180702a089685012314837592061a459487a309a143a18092887753625213046472952389574a1387625127964389584668517a0140237348261842a1576547236131268497965879500124037149583a6029454370b1954085a618a64976857213032a72538652763b44761532392864a807a603998012145943a5210786728367547690a2932650813a698719410324554398267241a8673a927464361582a561a958901240337582718415286a39247512861543a567897690124035a391086742627565a616341a847258a798953014320,
  0x365a267454a38506735274906a29438a76899581741003123a28907465169867542459671425a87a59873a1080269024313354190267a897b6195636529734152480608a7015324927356a4108256baa9628624328741978907530164359431a6250873a621426a25a37381520889794601537450849330a51874437160a565285a62483774996213012367a573846570143b9107a525a9a28971694863210432697794806715344301597662a542248a36879052130186744269852340786aa726043558985131798a79602102314480837654a06178567a1540385953484976276a210132750894b93586140a9041a6358a48726738947562101324262b18763267854a657149a29897183635950701340285674483756273269a4948162a8537950968370142106539657573a4432579a389a42180792708686501231447a32805169876348091764986501547765248a2130325038412a796983867576524523640b93187716985a103204,
  0x26a17058943533a18552467243685a9767698120142304539754538724367a362548180709470a698650123122094173a5868968a754650232569a8857a712901641032346a09137542847b5746467523a260b585784861099a1032315691280a734697a81715a3654a243715890654967013228351a209684789ba45698b9562374158976081750302413274a6675586323257a43a65818070974902856901231485917a640236763a713526482891a4860287790154359731265408a66b7921839654475139928670870153247649687547a64326a32a54618070798903584201231593701425a86864685b65932564857987a713912104023803a162459762374b647ba22659475814aa85971681032032a508179436752635326973586457a7486189121030429340a67812567572a9365748562781a4815969310402371a53962084385a37952346125714a687806790154323124a8760599653b6941356a724183a2088776015432,
  0x47893855483a49765323251468807a696375940121208a1236047592463469532a5638421749a9787a50603112862659723a5579632a8421659034890308a67780152147698793a56546172942369810798638a72055a012434962565746252317a93a24568807894798a06430121351a25307648985617386965173a836ba41574498a29705023201745843b37a565271a9449563828076a8629573012140624674a87b537169439265488070726905385a014213924768764162a5237649341895277638a55918012430382768377425a31697422914583a568957861901243045a3359542a6473165236a84298078a976875401213082475675546274137962329154683978516890012430375823675628721345768412365478995869100124309405874ba376810715642398452890656a1277921034376294765a3422a641462539a079873895604a801251353a01698427477604bb2594435986275a873810a59106231,
  0x7260435918a74a3b293750432b54981968718726261043058a65418557314ab4679a35836b54197a4099278860223013426807a95157625183391467a42918355a284768760901240325a49318067678a45427906823065a43189659857210432178564637a86432327194a9428563859356094a012107650a2819437b3746a83765a94943085645692589a0107312a3769657a854a1726423685907938a8972056401421395a898442a573a46243586210708b66709749501233189a3876267a4573164a4326859079695b805720121343837473864462759354813a208a0876905597601421265347b5532439572a326a49180709680a5796801234195247b352836463195232854a9807367957a6801214020a4387165969654592706b8235906741a91a52887103a344a509827631625763479398456284717a5196851034026a0872354918036391a540615392868778a627421305473a18965042861695485269a274139a3880776015423,
  0x819514627ba57368426239475a59499421568708a602330147346338061574503179468692977942826850a21501359798763585426a7139854268048032076579a014231783439358614074061973a589872970245865a621401357284267057a360244239056a6b953889476a78195104321899764837652b32659a96814a538724590687301421078657583a642756313489562807079a6029845014231756478358617044061953a865872240a35862792140134637456283a4493672a3a5146980782a6987530152102653627a4872a6354a4618925899078973056a0142316749572a563627a94946138a5a880798730562012314736454726a83963175a32a86495a7808769502012314765844385726a971465562894330772659948a012310340812597a6865b369a45432560a5741797a3801821064233a501468792756434207a3b845a98579267931150810642368748432857626973548931642500a87670599014213,
  0x59384794283663a741524b32679a87748656a930211055784954386062874a53256097a443a871a176069581021324963862572a317468a9176342855718786530a9013402810a23654976787464a791405918357a2309582214036754a2687259324861572531467a4997469858360110323974256573864242973563965184986308757a01412034907156a284656273243750a326589491871789651020438360142a75953478a354973965842a8562197361040216145307a98274545601a9748963017a749635862150320a153927846574b87706454a619039a27839612214035543b86974128765361754a5392486a2a4765890121038765435843657a8791264521845639a462a89701210343105296a8783786a307a64a6139872609732142150456598926842a547837329654389216aa546879201107338207a165949752607a3435706a362548928818765102143283a94071563646a3559264a126315498873582014207,
  0x263a19854077678269175431562a28749659380341205a04791836279463785726a43286053aa9415987651040125138a926047287325a975a21a645234687578690314109872a061534167572a3365a1135984648b84973a76095028120305a1829467853857626ba4956035764a1739a09181024329658217a40358430a8426b9260a571867985a179621045337820a95614343546a37569386549218761392781050423a7816254096743068490b2359a685771678a1a9531042323a705486921574628954633658478971313976510402243105296a8789785a307a6431987260975323142150463a20148597659637484570a39845857a8216906a13104232241a8906573766a3167a2351975149a048879086501423258994380585274a032940653a4a6a1768971579684103212385a758044328a70524659a73567817413a690694810321259735286054376a826240795a8291786987150a4361024136a593740a406718507a15643684538849762579210132,
  0x146938a05728527689752a41846532a4a70693799806502341194135076a28365a357064801569726a7289381421530496769a2318673426751498512a587083a675940142309a70528164343286a93640534658929887617159a710430245864672368a75a4376525826143977959084a011302254a3610987243807a5a267939385402488175696510431284a0127693536a53954646358927574891628171043028795132a4069280565b724230a985717a76a95681310424398a05271463805a0675143951862867a328979521404391a35206478765a765094091856a3677382291421503497a216504836bb0529576346950885771873a16a941024233a6092174855242457393965842b516178397a6104302476a146518576521463a238146589975397084031220417052689a3386430a91438165a7270995724862150342145a098376654526936a4832475928870517a0a40392617531a90642865a2679a4653897528410a38790756024131,
  0x48569785367a81743619526815a34a98570947012302198653b55813647356913619b48878496577a40a30212202a493715608694729157683a46247215997834035120275a372631a75273465a586143294495986087013120482657895724a36715422135489a4a365796870121303a425086197b86b467367a8359a4172049876034a55980121327849246956724837139a643821546a9657a587012103377381682a735637956414861593956407898a01422054326597817246a73615423426a8554788a76901210372495568468275a21956743861542a843a8796012103987546758a375164376495128516439849867a01202347678686347a1421563a286149559735798084032120468387a8764537465321432986a08507a659a097402312146367492368a7494376525826143877959085a01310287456484657a252176393182465977a539808401321084792487b245a723694b2495863539690815b8a67013210,
  0x864515a32768a367591248615a83867902759401423063925a71084197678742a631138546a9b5a38469750322104529664542768532164a3815a6277a9838794501213069437594258656479368145280709035a7861a0124321843a695702825b274a51a97245186931376694a5804312017469339b648643a8175a1734509985a9861752764201023824733797485a6246127a9329154a5657896480121035963976872145a563712934625917489805678012403877583943a7851372516a54816a39860736954014220543927483682a5453719a224186954a7656987012103485327610a92794167b31946729682541574a985860132035972b657a8642761532a3124856a4948678a71059023130475729426573a571a6422381459a186596408703213036892b4832765912765a2685149a8497957a860430132108639a671438536a192243695a0479980758705a64012321378764438176a29765433125486a5a46589297012130,
  0x79467514256a573619436815298070829075860132348572876954b2570365346290768a295a4a83697318102014760476898546170330a9516459a87282936217821503457ab3684709582704a36270593438aa5739841968510221675a865913772183a5a93754138a195440947386a801220673689145864381756214925673a5958612787390231044657365143472a8516321759485988640a79736013202258692754682847135647316592a945698a771401303215898657b578164a61234957837463949721a08b560231208326567218534265437a13659425a789791068043120417568934617876254a1135264a879738640590321206538954948265735729406861179498163a47851020323545128673a14326597963185a59a7207898640143203581976735488416a57347391b051a849627a58964201023412a035987686175742b63a593716436985418a7a8539021420379724438276a24159733691542a5a65789648012130,
  0x789651248735341876a49237651924896658759014023364427655182763372564a26315a89789518790123043489127583458a347623512764986479765918001502318a479827b1a51962b374839651790a0746986483032215875417a3418b362197a526a8394a8704976556012230563920b748364a547a25063651b453a987460897891023215a49485676387544329760559a8184a61a8973963110222076387513754a5a2139624561398079786385a401242097476954215a573492136a81498070826876a401323575a982379b61384615b79761532a605434951a8094276013208564457a431870560a35179594872a720862941821303687456895376148462195332845618079a967540122036872415873512674847326a13291456979698401203579438265732a76b842760954346a5893124179965810321046541563872aa79146534291868040926078790132354886743278a456a7439432518607097a905815012236,
  0x5805834160a75859314a0648a28a772472169952130368974350b9573a84432976051936587164a0674a8531022217486932483a72342b756438259a7905875696a841023110768547b933765204a5920a63441864a887169905571022137895461972375a461372615a9864805968a5273014203527589643272741a5634237615996945860718a01403247786912784a59a143643251a80764695379850122307637964562a14b61a79325814a8079890835650122346a58397544265807337206b4a58613a5789a38079610221445782964437652a1a57642a42815698769109a57802133059792384567842760a3a9705634456875648910a89102231957813b4278936428576a319436a7556aa87691095448023210487391678a732645121695a34865937a8365709012204279231674594b326a81374159269a5886837507013042427571846254367a1316945726a98389562807401520347786945864a42759613a26489807069053785012213,
  0x6745824954a67362354907839a1747918616558102023538796010ba5716840916375286549647238a59210432794538693826a7b442937506861417163475298103025748796b327680456b409a574598389926a3871063410522168337b09552a647452379066a397a8948635815a74102201679385413576049045136a6a5872320962958872130146459428755362a70862a7503424a8a79748351699610203170149605b76a814391065aa92508228374689072153345829168726321457824a769515877463538a906014302043761854b06875a63a15407958589849762163210432769521769831765245192476baa484735386098015302673981043408765140631a97589538a49786645210322471854b58a71532764a928156480896690359701422379753695a236463579a329645179843067884501221085873455731684462573132591a8793086a7690122041a436b1276a83b967135483265195a74659880479032210,
  0x8785679421172648a54a9251673956014984a5986720a0213033564b3579465827a434267153b085994a77aa3869086101212069b74325893527a864549a6327469139087a68520754a0213016a35647945a8713b319247569860549a7703826352a980214109674605852640ab24750a36a54193b136887a9578410232146579738b51582a36434796521468a3908a9685707249023101352748b743187a52374265a998605a528709866349a3101421064852976446053a4ba250936517a891387875a064910232159a4785b663805443297605598a986a849073461371022217968739b5465b34839472165584a934818a692265077a023110867345097673a4545237906a5382a46987a5948163102201876a13b76549514a387062469732859a495b90368254728a203110a945781b29186257b49125437a386539474987a66825102130047a68953724386752a35b26a4986504a732796589810402310145788572614324681a3b6b17a3590495a7908961584760123204075690b354178479153068652a85627847914a210332,
  0x76b68912746a573a64826539079043095885740122317662539357a157364238645a8070480a7685930124216747659425a157346365842a807082906874950132318673591586324359a32a5489807096470284630152177449768543617296436258940982a0378506970151236845915307168a9031a5764a0527946982768432105325864237563845754239706a39719586714962841030213538b07542876a39a7304658a1273896841076945910522165837605484a36545237906a392b8a846395719847102201687375b84586703423945602a615a7921388037996105241b081964a0765816371540a5a327895643a2896721043275354386478652329674058611895324167a978104032487516308746516401a57959027395694238687210432574389644a3568257349066a5123798614279851030215416486379b2b3a268571279456a549932157860840230a1a7269513768443826a711937546aa1424796195890083025,
  0x90718508165747395a01856253a826794762a492103345172957b78a5497631492a35680706a88a630459403212146225786785a45321679861953241779346a08035120598216554134a1679265983a0877a3796a08540124236849b853453ab81492753a98605820790a741536796a403221158541347824a2795b893452a7a5876609809640132317344267158127312974624a1589a76939588650123406584375688a5603260ab951a19759278481370964a10224359754937a2647b4756032186785918364a841951020326484705893856a452064a8496751a19639138a750710222365852406884b6032497a5a5468731167a0a57189941023231574765b784a25a439465932180790832076a689502431154637517a845261a4542813a083070598a766901242369a86b5494b53a642756365197b352819417840a871023208769132876415472623615a8a7380758a06994015423764a43269738b724432765a59060758b9634a8052a9b8023111,
  0x621b857a83b3a6741289145a83907483650796015242756944875b527193a39265488070a6906385710142237865348765532974632615898070964509a7810142237435b893074530a87612ab792a9683454986b98371254256210a1063968076420b78ab2759064a587853181349a3759610422184867394237068a35702a465861397691a495378051042218632078b537a560244973056aa595a26934897817610432146873478165a3627549823596409708970586101422376b9678164267143a34268b15a8079a53085790124324668158a43432a796326548a8070974705968501223197465573146a42a5673368495280798752986101423045983171253484392651361459a597286778600132404793185631748732465141a23899297865576001324087498576440a6432605976517b8a1a6739a3514809102232329412785163a454931256a8a274789567896030143207643910a71453041a679842a95a472908625687210353,
  0x65847158450817363047a5616a5872683a94709214032877853b58324436a75936254918079270a5668013214548987251463248675a6731a594a2945698916701303269475315384176463172a326a485807a8929640132054179532624651a731537a462685a8739249806a19870503214088794b248037643b7506965117a252694aa9810487105332874658401a855031697436254baa289726749012153036387b596370a547205963a538514a1469798680174103222a87604963275a049a40257641a3457689318579b681032213591860b365b017a8295a464a320890a98216134b5627a93217457757465b467283a4b1265a9a965105a873a9488096047303122154174216b842a593738691a405a069780386750142234514a6175853296a4328514a07908677903865014223894b532653a462432697513069a9807576a0425a84789021311754672b4a05682365a049865119a4823979106758a1043326874b428a65a36194425963807097370695185014223,
  0x894357153a14495673a3681459807a279645680132207354b37a1254297a1498152a807a866973086901423587874313627a573196243851a980724a69565801324058736495478a49267533284165807a8a596712014230724b9615a3422a649462539a079873875604a8015213473754957832439763625481807094609aa8650132127a43651a71855791a48a9563076932582608790142349a476934a76156279398512680787269350a580142345878496586723257b4638521807093470a9a65013214a74647957345a5472943859269083980705626a8b0211137a38726376515631a2a9613880707405629859013424743867b547a642a693a25461807079890358420132152455326742675a37a5640286191845791846879103032867387464067a83475960156289592034745a89213012687367484086a53475960156279b920342a47892130155468375648627a05273a569465a149981428187103032,
  0x8378659532648076973504a982215a49643175789610230163429760bb3a560244a73096259858989436a7817510432146532732a6482a3456132a54960998746789700123155798465b487ba36a72519332198a558264a6971070124034378b328746159761a44a2189597a365609852014320876293434a6871432176a293418695867508940153025836b944b68053a342790658651357a2a48790674810232169589387627a694515238a460844670928b57a0132318456937658a1463152a9286154785809729706013234794177681a2443759a13829456805726594a6801323087998361372586a769153413684a2a4540957967802320165748769586573453a749619426a859321472a820311086351b628559a6741463152a077804067259980132349886745675815736124432165a070205a978960132347a76531532439572a3256489807096a078946501324179735485a4164a25739368945280746975816a013220,
  0x536b36985a2764834932570616281597841a597104032667920853432867053275409a52995168134a7976810321465547394357a72364952a853418379860a62870141205833768094552476ba324305697a6495a879647018102132537257964833847156a64325197499726981a650140326926537832654a79354215294a633984708685012107546309137694858a410573391a57044217897958a62106235416789224a5783369247a8321549a7a8196650124035a4721896b25874a29746513865124854398970120636846758501473a643750a15439078796261288921540354147b85a33467a2556249b808a90207391667015423465a32567424365a1329a4658957789a07869001431263742278a623a715b482a53907497a68950168012453475364a12559247a1365914a807a7269830869015423935815a834735642a3425869a98867207a670501432146532a32562a36571329846579584897078690012314,
  0x797698348126675a1542816a070a2a50967485014233676349175a4247196542613a80307806975a580142325978635476a256793325146a8078499a6057180142327336b58426a15a316498152307867279ba08490152344349683478265639a38215648077a26a580719015234766753b34627a2369538649107479080a5283a015214a626b984376b54261923584687037089095a5701412359376835a864724296570356a17a89213467915103402538534624287563576940a86118947261939785104032927683462458703b397602a815a4589271a86195671032043864924586230723a5947616a987171643a595810430268742915657a346812345716a459886709794350123025793874692547860393260a458569173698185734a10201256a48379523485067542379066389a161879a48534102012a38971407a51363a491507682589260936874a5213402734267591a3825146459316726598776403a398015402,
  0x56ab4748a365429375066859851a617237149481023026a3767a184a6279512465138503079075864a901242375b37514ba26375418265139a758049870696801243256465475b8562194332564a980778a8a60971201423357546892637845792645343816928a7859071601430267848956776584a4521a976658821397439134230521061856847142576a6215a94715a9783474398365302210a1683654764873a4a135976235b74239768258920411079541485a2567142a4268159070a8a90367856014233877816961a56274313259a460780407a36595801242368538764175b356327a9831654249a9408a59836702112058476594865631942328546a8077986a50a71301423259549a428657964234931a859378627608071a01423534852467378a564526730a861819347619397851020427976524542613267459293568a0808738907560121346767139256483a7915821463797a48096508a5012432,
  0x8944537648576227964305865b18a1276459a181030325a24875238a6753295670418a975a12436679181030241769356484516a83731a56974852973a2748615203120275247865578143b242361597a959487966a8140133022484853616427813a5931a624a27a08697567590132045378693b46708581630a74691745034248b9985a76210123513567823a2167824971639182a465a978a4590421038946075437056a8246a7593565872a2ba899746014103231942786964802735324650a78928751391765b604a8102431648752782546a3752a4654683210a8069379908570234118284397532786049476a0234a62175a89a615574981032015843579b637206a455347960246152a618a7808739103421a38746b84670523372069a45641598143799868075103221539624638572563412a6543989037098078a670145125462373246852a365413295468949876705a7901231038275915736a8224951738351469476a870685014302,
  0x71a4826716a74241563a536849189753946085032120258781455418a2134a793896541a4965779286013230978481973827346512a3174956a5469485a6987012203348a7913670485684a1073957361044aa9896527862105232695178b26a175841956723862541a745a849601320354372ba8534632956704ba9571459146326881a103702859489346a8542957306518798511a67262447a1033029686454753a692356a04415a78511a92867247910330250891484a605403197562a7249876a256a419872130336572964372865291574a36815a2984165a849701233069ab654895876241a469752834a457332197186305210a6558493753678443a5917663297849217642582031107435684375a943275123541a68074980760a6995801213225865749465a0739567414a878311483267a96510302248748ba546738263259407129887171a69a55641033024754271656781b54aa3752469259869304a6817013302,
  0xa29842873636148b5413276a692593476579a08b450131208769954368075418076a47319056a328692752954821401396a8783b7159785136454a6937362854197a93568021420189873563478b749263a13264a5975679510840322101484677462531273169a168594358a7587904603212065234579837652a14275a638a497263881397650142106292358938765167934294215367895186407a043120]

def verified : Bool :=
  ((List.range 6).all fun j => (E19RowOrderHints.bank radix hints j).all E19CensusAdvance.regular) &&
    E19PhysicalPages.check colors (E19RowOrderHints.bank radix hints 6)

theorem ready (pass : verified = true) : E19PartialChild.RankComplete 6 := by
  intro rows geometry count
  obtain ⟨regularity,palettes⟩ := Bool.and_eq_true_iff.mp pass
  have good (j : Nat) (hj : j < 6) (p : Family) (hp : p ∈ E19RowOrderHints.bank radix hints j) :
      E19CensusAdvance.regular p = true :=
    List.all_eq_true.mp (List.all_eq_true.mp regularity j (List.mem_range.mpr hj)) p hp
  obtain ⟨ordered,perm,legal⟩ := E19CensusOrder.arrange geometry
  obtain ⟨model,member,iso⟩ := E19RowOrderHints.represented radix hints good ordered legal
    (perm.nodup geometry.distinct) (perm.length_eq.symm.trans count)
  obtain ⟨q,code,relation,last⟩ := E19PhysicalPages.all_sound palettes model member
  exact ⟨q,code,E19Unordered.trans (E19Unordered.trans (equivalent_of_perm perm) iso) relation,last⟩

end E19CompactSix

set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
  exact E19ExactPartialChildren.six (E19CompactSix.ready (by decide +kernel))
