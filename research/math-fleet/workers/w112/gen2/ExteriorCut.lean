import Mathlib

/-!
# Connectivity after excluding ridges

Vertices are outside the selected ridge. A forbidden ridge can exclude a
vertex, or the edge between two surviving vertices. These definitions use the
original simplices so that signed boundary transport can use the same data.
-/

namespace W112.ExteriorCut

variable {m : ℕ}

def Allowed (P : Finset (Finset (Fin m))) (r : Finset (Fin m)) (v : Fin m) : Prop :=
  v ∉ r ∧ ∀ s ∈ P, ¬ s ⊆ insert v r

def GoodEdge (P : Finset (Finset (Fin m))) (r : Finset (Fin m)) (v w : Fin m) : Prop :=
  v ≠ w ∧ Allowed P r v ∧ Allowed P r w ∧ ∀ s ∈ P, ¬ s ⊆ insert w (insert v r)

def Joined (P : Finset (Finset (Fin m))) (r : Finset (Fin m)) : Prop :=
  ∀ v w, Allowed P r v → Allowed P r w → Relation.ReflTransGen (GoodEdge P r) v w


private def shapes (P : Finset (Finset (Fin m))) (r : Finset (Fin m)) :=
  P.image (fun s => s \ r)

private theorem singleton_shape {n : ℕ} {P : Finset (Finset (Fin m))} {r : Finset (Fin m)}
    (hr : r.card = n) (fresh : r ∉ P) (degrees : ∀ s ∈ P, s.card = n)
    {v : Fin m} (hv : v ∉ r) (h : ¬ Allowed P r v) : {v} ∈ shapes P r := by
  classical
  by_contra no
  apply h
  refine ⟨hv, ?_⟩
  intro s hs sub
  have outside : ¬ s ⊆ r := by
    intro sr
    have eq : s = r := Finset.eq_of_subset_of_card_le sr (by rw [hr, degrees s hs])
    exact fresh (eq ▸ hs)
  have vin : v ∈ s := by
    by_contra miss
    apply outside
    intro u hu
    exact (Finset.mem_insert.mp (sub hu)).resolve_left (fun z => miss (z ▸ hu))
  apply no
  apply Finset.mem_image.mpr
  refine ⟨s, hs, ?_⟩
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨us, ur⟩
    exact (Finset.mem_insert.mp (sub us)).resolve_right ur
  · rintro rfl
    exact ⟨vin, hv⟩

private theorem pair_shape {P : Finset (Finset (Fin m))} {r : Finset (Fin m)}
    {v w : Fin m} (ne : v ≠ w) (vok : Allowed P r v) (wok : Allowed P r w)
    (h : ¬ GoodEdge P r v w) : {v, w} ∈ shapes P r := by
  classical
  by_contra no
  apply h
  refine ⟨ne, vok, wok, ?_⟩
  intro s hs sub
  have vin : v ∈ s := by
    by_contra miss
    apply wok.2 s hs
    intro u hu
    rcases Finset.mem_insert.mp (sub hu) with hw | hi
    · exact hw.symm ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        ((Finset.mem_insert.mp hi).resolve_left (fun eq => miss (eq ▸ hu)))
  have win : w ∈ s := by
    by_contra miss
    apply vok.2 s hs
    intro u hu
    exact (Finset.mem_insert.mp (sub hu)).resolve_left (fun eq => miss (eq ▸ hu))
  apply no
  apply Finset.mem_image.mpr
  refine ⟨s, hs, ?_⟩
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨us, ur⟩
    rcases Finset.mem_insert.mp (sub us) with hw | hi
    · exact Or.inr hw
    · exact Or.inl ((Finset.mem_insert.mp hi).resolve_right ur)
  · rintro (rfl | rfl)
    · exact ⟨vin, vok.1⟩
    · exact ⟨win, wok.1⟩

private def encode (D A B : Finset (Fin m)) :
    (↥D ⊕ ↥A × ↥B) → Finset (Fin m)
  | .inl z => {z.val}
  | .inr (a,b) => {a.val,b.val}

private theorem encode_injective (D A B : Finset (Fin m)) (sep : Disjoint A B) :
    Function.Injective (encode D A B) := by
  have ab (a : ↥A) (b : ↥B) : a.val ≠ b.val :=
    fun eq => Finset.disjoint_left.mp sep a.property (eq.symm ▸ b.property)
  have notpair (z : ↥D) (a : ↥A) (b : ↥B) :
      ({z.val} : Finset (Fin m)) ≠ {a.val,b.val} := by
    intro eq
    have h₁ : a.val ∈ ({z.val} : Finset (Fin m)) := eq.symm ▸ Finset.mem_insert_self _ _
    have h₂ : b.val ∈ ({z.val} : Finset (Fin m)) :=
      eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ab a b ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)
  intro i j eq
  rcases i with z | ⟨a,b⟩
  · rcases j with y | ⟨c,d⟩
    · apply congrArg Sum.inl
      apply Subtype.ext
      simpa [encode] using eq
    · exact (notpair z c d eq).elim
  · rcases j with z | ⟨c,d⟩
    · exact (notpair z a b eq.symm).elim
    · change ({a.val,b.val} : Finset (Fin m)) = {c.val,d.val} at eq
      have ma : a.val ∈ ({c.val,d.val} : Finset (Fin m)) := eq ▸ Finset.mem_insert_self _ _
      have mb : b.val ∈ ({c.val,d.val} : Finset (Fin m)) :=
        eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ma mb
      exact congrArg Sum.inr (Prod.ext (Subtype.ext (ma.resolve_right (ab a d)))
        (Subtype.ext (mb.resolve_left (Ne.symm (ab c b)))))

private def cutShapes (D A B : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  Finset.univ.image (encode D A B)

private theorem cutShapes_card (D A B : Finset (Fin m)) (sep : Disjoint A B) :
    (cutShapes D A B).card = D.card + A.card * B.card := by
  classical
  rw [cutShapes, Finset.card_image_of_injective _ (encode_injective D A B sep)]
  simp

private theorem cutShapes_subset {n : ℕ} {P : Finset (Finset (Fin m))} {r D A B : Finset (Fin m)}
    (hr : r.card = n) (fresh : r ∉ P) (degrees : ∀ s ∈ P, s.card = n)
    (bad : ∀ d ∈ D, d ∉ r ∧ ¬ Allowed P r d) (left : ∀ a ∈ A, Allowed P r a)
    (right : ∀ b ∈ B, Allowed P r b) (sep : Disjoint A B)
    (cut : ∀ a ∈ A, ∀ b ∈ B, ¬ GoodEdge P r a b) : cutShapes D A B ⊆ shapes P r := by
  intro f hf
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
  rcases x with d | ⟨a,b⟩
  · exact singleton_shape hr fresh degrees (bad d d.property).1 (bad d d.property).2
  · have ne : a.val ≠ b.val :=
      fun eq => Finset.disjoint_left.mp sep a.property (eq.symm ▸ b.property)
    exact pair_shape ne (left a a.property) (right b b.property) (cut a a.property b b.property)

/-- Each deleted vertex and each crossing pair requires its own forbidden ridge. -/
theorem cut_bound {n : ℕ} {P : Finset (Finset (Fin m))} {r D A B : Finset (Fin m)}
    (hr : r.card = n) (fresh : r ∉ P) (degrees : ∀ s ∈ P, s.card = n)
    (bad : ∀ d ∈ D, d ∉ r ∧ ¬ Allowed P r d) (left : ∀ a ∈ A, Allowed P r a)
    (right : ∀ b ∈ B, Allowed P r b) (sep : Disjoint A B)
    (cut : ∀ a ∈ A, ∀ b ∈ B, ¬ GoodEdge P r a b) :
    D.card + A.card * B.card ≤ P.card := by
  rw [← cutShapes_card D A B sep]
  exact (Finset.card_le_card (cutShapes_subset hr fresh degrees bad left right sep cut)).trans
    Finset.card_image_le

private theorem product_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : a+b ≤ a*b+1 := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b => simp only [Nat.succ_mul, Nat.mul_succ]; omega

private theorem tight_factor {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a*b+1 ≤ a+b) : a=1 ∨ b=1 := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have hz : a*b=0 := by
        simp only [Nat.succ_mul, Nat.mul_succ] at h
        omega
      rcases Nat.mul_eq_zero.mp hz with h | h
      · left
        omega
      · right
        omega

private theorem split_at {P : Finset (Finset (Fin m))} {r : Finset (Fin m)} {v w : Fin m}
    (vok : Allowed P r v) (wok : Allowed P r w)
    (no : ¬ Relation.ReflTransGen (GoodEdge P r) v w) :
    ∃ D A B : Finset (Fin m),
      (∀ d ∈ D, d ∉ r ∧ ¬ Allowed P r d) ∧
      (∀ a ∈ A, Allowed P r a) ∧ (∀ b ∈ B, Allowed P r b) ∧ Disjoint A B ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ GoodEdge P r a b) ∧ A.Nonempty ∧ B.Nonempty ∧
      D.card+A.card+B.card=m-r.card := by
  classical
  let V := (Finset.univ : Finset (Fin m)) \ r
  let U := V.filter (Allowed P r)
  let A := U.filter (fun u => Relation.ReflTransGen (GoodEdge P r) v u)
  let B := U \ A
  let D := V \ U
  have memU (u : Fin m) : u ∈ U ↔ Allowed P r u := by
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.1⟩,h⟩
  have sa : A ⊆ U := Finset.filter_subset _ _
  have su : U ⊆ V := Finset.filter_subset _ _
  have sep : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)
  have va : v ∈ A := Finset.mem_filter.mpr ⟨(memU v).mpr vok, Relation.ReflTransGen.refl⟩
  have wb : w ∈ B := Finset.mem_sdiff.mpr ⟨(memU w).mpr wok, fun h => no (Finset.mem_filter.mp h).2⟩
  refine ⟨D,A,B,?_,fun a ha => (memU a).mp (sa ha),
    fun b hb => (memU b).mp (Finset.mem_sdiff.mp hb).1,sep,?_,⟨v,va⟩,⟨w,wb⟩,?_⟩
  · intro d hd
    exact ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).2,
      fun h => (Finset.mem_sdiff.mp hd).2 ((memU d).mpr h)⟩
  · intro a ha b hb edge
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hb).1, (Finset.mem_filter.mp ha).2.tail edge⟩)
  · have cv : V.card = m-r.card := by
      simp [V, Finset.card_sdiff_of_subset (Finset.subset_univ r)]
    have cd : D.card = V.card-U.card := Finset.card_sdiff_of_subset su
    have cb : B.card = U.card-A.card := Finset.card_sdiff_of_subset sa
    have au := Finset.card_le_card sa
    have uv := Finset.card_le_card su
    omega

/-- With at most two fewer blockers than exterior vertices, all surviving vertices are joined. -/
theorem joined_of_small {n : ℕ} {P : Finset (Finset (Fin m))} {r : Finset (Fin m)}
    (hr : r.card = n) (fresh : r ∉ P) (degrees : ∀ s ∈ P, s.card = n)
    (budget : P.card + 2 ≤ m-n) : Joined P r := by
  classical
  intro v w vok wok
  by_contra no
  obtain ⟨D,A,B,bad,left,right,sep,cut,ha,hb,total⟩ := split_at vok wok no
  have lower := cut_bound hr fresh degrees bad left right sep cut
  have bound := product_bound (Finset.card_pos.mpr ha) (Finset.card_pos.mpr hb)
  omega

/-- Equality in the cut bound isolates one vertex on one side, and every
forbidden ridge has the singleton or crossing-pair exterior support forced by the cut. -/
theorem tight_cut {n : ℕ} {P : Finset (Finset (Fin m))} {r D A B : Finset (Fin m)}
    (hr : r.card = n) (fresh : r ∉ P) (degrees : ∀ s ∈ P, s.card = n)
    (bad : ∀ d ∈ D, d ∉ r ∧ ¬ Allowed P r d) (left : ∀ a ∈ A, Allowed P r a)
    (right : ∀ b ∈ B, Allowed P r b) (sep : Disjoint A B)
    (cut : ∀ a ∈ A, ∀ b ∈ B, ¬ GoodEdge P r a b)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (tight : P.card+1 = D.card+A.card+B.card) :
    (A.card=1 ∨ B.card=1) ∧
    ∀ s ∈ P, (∃ d ∈ D, s \ r = {d}) ∨ ∃ a ∈ A, ∃ b ∈ B, s \ r = {a,b} := by
  classical
  have lower := cut_bound hr fresh degrees bad left right sep cut
  have ap := Finset.card_pos.mpr ha
  have bp := Finset.card_pos.mpr hb
  have upper := product_bound ap bp
  have ab := tight_factor ap bp (by omega)
  refine ⟨ab, ?_⟩
  have sub := cutShapes_subset hr fresh degrees bad left right sep cut
  have hs : (shapes P r).card ≤ P.card := Finset.card_image_le
  have eq : cutShapes D A B = shapes P r := Finset.eq_of_subset_of_card_le sub (by
    rw [cutShapes_card D A B sep]
    omega)
  intro s sm
  have fm : s \ r ∈ cutShapes D A B := eq.symm ▸ (Finset.mem_image.mpr ⟨s, sm, rfl⟩ :
    s \ r ∈ shapes P r)
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp fm
  rcases x with d | ⟨a,b⟩
  · exact Or.inl ⟨d, d.property, hx.symm⟩
  · exact Or.inr ⟨a, a.property, b, b.property, hx.symm⟩


private theorem unique_support_of_center {P : Finset (Finset (Fin m))} {r D A B : Finset (Fin m)}
    (bad : ∀ d ∈ D, d ∉ r ∧ ¬ Allowed P r d) (left : ∀ a ∈ A, Allowed P r a)
    (right : ∀ b ∈ B, Allowed P r b) (sep : Disjoint A B) (one : A.card=1)
    (forms : ∀ s ∈ P, (∃ d ∈ D, s \ r = {d}) ∨ ∃ a ∈ A, ∃ b ∈ B, s \ r = {a,b})
    (inj : Set.InjOn (fun s : Finset (Fin m) => s \ r) (↑P)) :
    ∀ s ∈ P, ∃ v ∈ s, v ∉ r ∧ ∀ t ∈ P, v ∈ t → t=s := by
  classical
  obtain ⟨center,hcenter⟩ := Finset.card_eq_one.mp one
  have ac {a : Fin m} (ha : a ∈ A) : a = center := Finset.mem_singleton.mp (hcenter ▸ ha)
  intro s hs
  rcases forms s hs with ⟨d,hd,es⟩ | ⟨a,ha,b,hb,es⟩
  · have dm : d ∈ s \ r := es.symm ▸ Finset.mem_singleton_self d
    refine ⟨d,(Finset.mem_sdiff.mp dm).1,(Finset.mem_sdiff.mp dm).2,?_⟩
    intro t ht dt
    have dt' : d ∈ t \ r := Finset.mem_sdiff.mpr ⟨dt,(bad d hd).1⟩
    rcases forms t ht with ⟨e,_,et⟩ | ⟨c,hc,f,hf,et⟩
    · have de : d=e := Finset.mem_singleton.mp (et ▸ dt')
      exact inj ht hs (by change t \ r = s \ r; rw [et,es,de])
    · have hmem : d ∈ ({c,f} : Finset (Fin m)) := et ▸ dt'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact ((bad d hd).2 (h.symm ▸ left c hc)).elim
      · exact ((bad d hd).2 (h.symm ▸ right f hf)).elim
  · have bm : b ∈ s \ r :=
      es.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    refine ⟨b,(Finset.mem_sdiff.mp bm).1,(Finset.mem_sdiff.mp bm).2,?_⟩
    intro t ht bt
    have bt' : b ∈ t \ r := Finset.mem_sdiff.mpr ⟨bt,(right b hb).1⟩
    rcases forms t ht with ⟨d,hd,et⟩ | ⟨c,hc,f,_,et⟩
    · have bd : b=d := Finset.mem_singleton.mp (et ▸ bt')
      exact ((bad d hd).2 (bd ▸ right b hb)).elim
    · have hmem : b ∈ ({c,f} : Finset (Fin m)) := et ▸ bt'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have bf := hmem.resolve_left (fun eq => Finset.disjoint_left.mp sep hc (eq ▸ hb))
      exact inj ht hs (by change t \ r = s \ r; rw [et,es,ac ha,ac hc,bf])

/-- At the first possible connectivity failure, every forbidden ridge has
an exterior vertex belonging to no other forbidden ridge. -/
theorem private_vertex_of_not_joined {n : ℕ} {P : Finset (Finset (Fin m))} {r : Finset (Fin m)}
    (hr : r.card=n) (fresh : r∉P) (degrees : ∀ s∈P, s.card=n)
    (budget : P.card+1=m-n) (failure : ¬Joined P r) :
    ∀ s∈P, ∃ v∈s, v∉r ∧ ∀ t∈P, v∈t → t=s := by
  classical
  by_contra no
  apply failure
  intro v w vok wok
  by_contra notReach
  obtain ⟨D,A,B,bad,left,right,sep,cut,ha,hb,total⟩ := split_at vok wok notReach
  have tight : P.card+1=D.card+A.card+B.card := by omega
  obtain ⟨either,forms⟩ := tight_cut hr fresh degrees bad left right sep cut ha hb tight
  have sub := cutShapes_subset hr fresh degrees bad left right sep cut
  have shapeLower := Finset.card_le_card sub
  rw [cutShapes_card D A B sep] at shapeLower
  have upper : (shapes P r).card ≤ P.card := Finset.card_image_le
  have bound := product_bound (Finset.card_pos.mpr ha) (Finset.card_pos.mpr hb)
  have inj : Set.InjOn (fun s : Finset (Fin m) => s \ r) (↑P) :=
    Finset.injOn_of_card_image_eq (show (shapes P r).card = P.card by omega)
  apply no
  rcases either with one | one
  · exact unique_support_of_center bad left right sep one forms inj
  · apply unique_support_of_center bad right left sep.symm one _ inj
    intro s hs
    rcases forms s hs with single | ⟨a,ha,b,hb,eq⟩
    · exact Or.inl single
    · exact Or.inr ⟨b,hb,a,ha,eq.trans (Finset.pair_comm a b)⟩

end W112.ExteriorCut
