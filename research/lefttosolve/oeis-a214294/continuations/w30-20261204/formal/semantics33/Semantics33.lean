import OMAStatements.S_oeis_a214294

/-!
Side-33 geometry, a conditional whole-board bound, and a kernel RUP pilot.
Adapted from math-work worker W10, checkpoint baff14066af3401d231f9ac785a589d1e6b4abf1.
The elementary area and placement lemmas are adapted from lania980's pinned
size-32 release, revision 974ab30ad358e7546d99539d1fcaf341867a228d.
All bounds below retain an explicit, presently unproved certificate assumption.
-/

open OMA.S_oeis_a214294

namespace Packing33Pilot

abbrev Cell := ℕ × ℕ
abbrev Tile := Finset Cell
abbrev Family := Finset Tile

def board (n : ℕ) : Tile := Finset.range n ×ˢ Finset.range n
def covered (F : Family) : Tile := F.biUnion id
def holes (n : ℕ) (F : Family) : Tile := board n \ covered F

theorem mem_board {n : ℕ} {p : Cell} : p ∈ board n ↔ p.1 < n ∧ p.2 < n := by
  simp [board]

theorem mem_shape {i j a b r c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    (r,c) ∈ vCells i j a b ↔
      i ≤ r ∧ r < i+3 ∧ j ≤ c ∧ c < j+3 ∧ (r=i+2*a ∨ c=j+2*b) := by
  simp only [vCells, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨k,hk,e1,e2⟩ | ⟨k,hk,e1,e2⟩) <;> omega
  · rintro ⟨_,_,_,_,e|e⟩
    · left; exact ⟨c-j, by omega, by omega, by omega⟩
    · right; exact ⟨r-i, by omega, by omega, by omega⟩

theorem vCells_card (i j a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    (vCells i j a b).card = 5 := by
  have tr : vCells i j a b = (vCells 0 0 a b).image
      (fun p : Cell => (i+p.1,j+p.2)) := by
    simp [vCells, Finset.image_union, Finset.image_image, Function.comp_def]
  have inj : Function.Injective (fun p : Cell => (i+p.1,j+p.2)) := by
    rintro ⟨r,c⟩ ⟨s,d⟩ e
    simpa using e
  rw [tr, Finset.card_image_of_injective _ inj]
  interval_cases a <;> interval_cases b <;> decide

theorem covered_subset {n : ℕ} {F : Family} (h : IsPacking n F) :
    covered F ⊆ board n := by
  rintro ⟨r,c⟩ hp
  obtain ⟨s, hs, hps⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := h.1 s hs
  have hp := (mem_shape ha hb).mp hps
  apply mem_board.mpr
  dsimp
  omega

theorem cover_card {n : ℕ} {F : Family} (h : IsPacking n F) :
    (covered F).card = 5*F.card := by
  rw [covered, Finset.card_biUnion h.2]
  calc
    ∑ x ∈ F, (id x).card = ∑ _ ∈ F, 5 := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := h.1 x hx
      exact vCells_card i j a b ha hb
    _ = 5*F.card := by simp [Nat.mul_comm]

theorem area {n : ℕ} {F : Family} (h : IsPacking n F) :
    (holes n F).card + 5*F.card = n*n := by
  simpa only [holes,cover_card h,board,Finset.card_product,Finset.card_range]
    using Finset.card_sdiff_add_card_eq_card (covered_subset h)

theorem packing_subset {n : ℕ} {F G : Family} (hF : IsPacking n F)
    (hGF : G ⊆ F) : IsPacking n G := by
  constructor
  · intro s hs
    exact hF.1 s (hGF hs)
  · intro s hs t ht ne
    exact hF.2 (hGF hs) (hGF ht) ne

/-- An at-least-215 packing can be reduced to an exact-215 packing.
Its fourteen-hole conclusion is about the selected subpacking. -/
theorem exact_fourteen_subpacking {F : Family} (hF : IsPacking 33 F)
    (large : 215 ≤ F.card) :
    ∃ G : Family, IsPacking 33 G ∧ G.card=215 ∧ (holes 33 G).card=14 := by
  obtain ⟨G,hGF,hG⟩ := Finset.exists_subset_card_eq large
  have packing := packing_subset hF hGF
  have ha := area packing
  exact ⟨G,packing,hG,by omega⟩

theorem anchor_orient_injective {i j a b k l c d : ℕ}
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (eq : vCells i j a b=vCells k l c d) :
    i=k ∧ j=l ∧ a=c ∧ b=d := by
  have push {r u : ℕ} (h : i ≤ r ∧ r < i+3 ∧ j ≤ u ∧ u < j+3 ∧
      (r=i+2*a ∨ u=j+2*b)) :=
    (mem_shape hc hd).mp (eq ▸ (mem_shape ha hb).mpr h)
  have x0 := push (r:=i) (u:=j+2*b) (by omega)
  have x2 := push (r:=i+2) (u:=j+2*b) (by omega)
  have y0 := push (r:=i+2*a) (u:=j) (by omega)
  have y2 := push (r:=i+2*a) (u:=j+2) (by omega)
  have xa := push (r:=i+2*a) (u:=j+1) (by omega)
  have yb := push (r:=i+1) (u:=j+2*b) (by omega)
  omega

/-- All 4(33-2)^2 physical placements, without any symmetry restriction. -/
abbrev Slot := Fin 31 × Fin 31 × Fin 2 × Fin 2
def slotShape (t : Slot) : Tile := vCells t.1 t.2.1 t.2.2.1 t.2.2.2
def active (x : Slot → Bool) := Finset.univ.filter (fun t => x t=true)
def selectedCover (x : Slot → Bool) : Tile := (active x).biUnion slotShape
def selectedHoles (x : Slot → Bool) : Tile := board 33 \ selectedCover x
def compatible (x : Slot → Bool) : Prop :=
  (active x : Set Slot).PairwiseDisjoint slotShape

theorem slot_inj : Function.Injective slotShape := by
  rintro ⟨i,j,a,b⟩ ⟨k,l,c,d⟩ e
  have g := anchor_orient_injective (i:=i) (j:=j) (a:=a) (b:=b)
    (k:=k) (l:=l) (c:=c) (d:=d) (by omega) (by omega) (by omega) (by omega) e
  simp only [Prod.mk.injEq, Fin.ext_iff]
  exact g

theorem slot_legal (t : Slot) : slotShape t ∈ placements 33 :=
  ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,by omega,by omega,by omega,by omega,rfl⟩

theorem shape_representable {s : Tile} (h : s ∈ placements 33) :
    ∃ t : Slot, slotShape t=s := by
  obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := h
  exact ⟨(⟨i,by omega⟩,⟨j,by omega⟩,⟨a,by omega⟩,⟨b,by omega⟩),rfl⟩

def select (F : Family) (t : Slot) : Bool := decide (slotShape t∈F)

theorem select_compatible {F : Family} (hF : IsPacking 33 F) :
    compatible (select F) := by
  intro a ha b hb neq
  have hs (q : Slot) (z : q∈active (select F)) : slotShape q∈F := by
    simpa [active, select] using z
  exact hF.2 (hs _ ha) (hs _ hb) (fun e => neq (slot_inj e))

theorem projection_covers {F : Family} (hF : IsPacking 33 F) {p : Cell} :
    p∈selectedCover (select F) ↔ p∈covered F := by
  constructor
  · intro hp
    obtain ⟨t,ht,hp⟩ := Finset.mem_biUnion.mp hp
    have h : slotShape t ∈ F := by simpa [active,select] using ht
    exact Finset.mem_biUnion.mpr ⟨slotShape t,h,hp⟩
  · intro hp
    obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨t,rfl⟩ := shape_representable (hF.1 _ hs)
    exact Finset.mem_biUnion.mpr ⟨t,by simpa [active,select] using hs,hp⟩

theorem projection_holes {F : Family} (hF : IsPacking 33 F) :
    holes 33 F = selectedHoles (select F) := by
  ext p
  simp only [holes,selectedHoles,Finset.mem_sdiff,projection_covers hF]

theorem upper_of_finite_bound
    (cert : ∀ x : Slot → Bool, compatible x → 14 < (selectedHoles x).card) :
    OMA.S_oeis_a214294.a 33 ≤ 214 := by
  unfold OMA.S_oeis_a214294.a
  apply csSup_le'
  rintro k ⟨F,hF,rfl⟩
  have ha := area hF
  have hh : 14 < (holes 33 F).card := by
    rw [projection_holes hF]
    exact cert _ (select_compatible hF)
  omega

/-- This is a conditional bridge, not an assertion that the missing certificate exists. -/
theorem disproof_of_finite_bound
    (cert : ∀ x : Slot → Bool, compatible x → 14 < (selectedHoles x).card) :
    ¬ (type_of% @OMA.S_oeis_a214294.main) := by
  intro conjecture
  have lower := conjecture 33 (by decide)
  norm_num at lower
  have upper := upper_of_finite_bound cert
  omega

/-- An exact-fourteen-hole refutation is also sufficient, by subpacking selection. -/
theorem disproof_of_exact_hole_refutation
    (cert : ∀ x : Slot → Bool, compatible x → (selectedHoles x).card≠14) :
    ¬ (type_of% @OMA.S_oeis_a214294.main) := by
  have upper : OMA.S_oeis_a214294.a 33 ≤ 214 := by
    unfold OMA.S_oeis_a214294.a
    apply csSup_le'
    rintro k ⟨F,hF,rfl⟩
    by_contra! large
    obtain ⟨G,hG,_,holesG⟩ := exact_fourteen_subpacking hF (by omega)
    rw [projection_holes hG] at holesG
    exact cert _ (select_compatible hG) holesG
  intro conjecture
  have lower := conjecture 33 (by decide)
  norm_num at lower
  omega

abbrev CellId := Fin 1089
def pointOf (p : CellId) : Cell := (p.val / 33,p.val % 33)
def pointCode (p : Cell) : ℕ := p.1*33+p.2

theorem code_point (p : CellId) : pointCode (pointOf p)=p.val := by
  simp only [pointOf,pointCode]
  omega

theorem point_inside (p : CellId) : pointOf p ∈ board 33 := by
  simp only [board,pointOf,Finset.mem_product,Finset.mem_range]
  omega

theorem pointCode_inj {p q : Cell} (hp : p∈board 33) (hq : q∈board 33)
    (h : pointCode p=pointCode q) : p=q := by
  rcases p with ⟨r,c⟩
  rcases q with ⟨s,d⟩
  have hp' := mem_board.mp hp
  have hq' := mem_board.mp hq
  simp only [pointCode] at h
  simp only [Prod.mk.injEq]
  dsimp at hp' hq'
  omega

def encodedHoles (x : Slot → Bool) : Finset ℕ := (selectedHoles x).image pointCode

theorem encodedHoles_card (x : Slot → Bool) :
    (encodedHoles x).card = (selectedHoles x).card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq h
  exact pointCode_inj (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1 h

theorem mem_encodedHoles (x : Slot → Bool) (p : CellId) :
    p.val ∈ encodedHoles x ↔ pointOf p ∈ selectedHoles x := by
  constructor
  · intro h
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp h
    have same : q=pointOf p :=
      pointCode_inj (Finset.mem_sdiff.mp hq).1 (point_inside p) (eq.trans (code_point p).symm)
    simpa [same] using hq
  · intro h
    exact Finset.mem_image.mpr ⟨pointOf p,h,code_point p⟩

end Packing33Pilot


/-! Semantic witnesses for the sequential counter in the unrestricted
33-square baseline. Counter (i,j) means that the prefix through i contains
at least j+1 holes. No UNSAT assertion is made here. -/

namespace Packing33Pilot

def prefixCount (H : Finset ℕ) (i : ℕ) : ℕ := (H.filter (fun a => a < i)).card

theorem prefix_succ (H : Finset ℕ) (i : ℕ) :
    prefixCount H (i+1) = prefixCount H i + if i∈H then 1 else 0 := by
  by_cases hi : i∈H
  · have eq : H.filter (fun a => a < i+1) = insert i (H.filter (fun a => a < i)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ha,hlt⟩
        by_cases he : a=i
        · exact Or.inl he
        · exact Or.inr ⟨ha,by omega⟩
      · rintro (rfl | ⟨ha,hlt⟩)
        · exact ⟨hi,by omega⟩
        · exact ⟨ha,by omega⟩
    have outside : i∉H.filter (fun a => a < i) := by simp
    simp only [prefixCount,eq,Finset.card_insert_of_notMem outside,if_pos hi]
  · have eq : H.filter (fun a => a < i+1) = H.filter (fun a => a < i) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha,hlt⟩
        have ne : a≠i := fun e => hi (e ▸ ha)
        exact ⟨ha,by omega⟩
      · rintro ⟨ha,hlt⟩
        exact ⟨ha,by omega⟩
    simp only [prefixCount,eq,if_neg hi,Nat.add_zero]

theorem prefix_le_total (H : Finset ℕ) (i : ℕ) : prefixCount H i ≤ H.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem prefix_mono_succ (H : Finset ℕ) (i : ℕ) :
    prefixCount H i ≤ prefixCount H (i+1) := by
  rw [prefix_succ]
  omega

theorem counter_seed (H : Finset ℕ) (i : ℕ) (hi : i∈H) :
    0 < prefixCount H (i+1) := by
  rw [prefix_succ,if_pos hi]
  omega

theorem counter_carry (H : Finset ℕ) (i j : ℕ) (h : j < prefixCount H i) :
    j < prefixCount H (i+1) := lt_of_lt_of_le h (prefix_mono_succ H i)

theorem counter_step (H : Finset ℕ) (i j : ℕ) (hi : i∈H)
    (h : j < prefixCount H i) : j+1 < prefixCount H (i+1) := by
  rw [prefix_succ,if_pos hi]
  omega

theorem counter_overflow (H : Finset ℕ) (hc : H.card ≤ 14) (i : ℕ) (hi : i∈H) :
    ¬ 13 < prefixCount H i := by
  have h := prefix_le_total H (i+1)
  rw [prefix_succ,if_pos hi] at h
  omega

end Packing33Pilot


/-! Sound primitive clauses for the unrestricted 33 by 33 exact-cover model.
The sequential counter follows prior_model.py in lania980's 09:37 release.
This file proves that an at-most-fourteen-hole packing satisfies every valid
primitive clause. An UNSAT certificate is still an explicit assumption. -/

open OMA.S_oeis_a214294 Std.Sat

namespace Packing33Pilot

inductive Variable
  | place (t : Slot)
  | hole (p : CellId)
  | counter (p : CellId) (j : Fin 14)
  deriving DecidableEq

def slotCode (t : Slot) : ℕ := (((t.1.val*31+t.2.1.val)*2+t.2.2.1.val)*2+t.2.2.2.val)

/-- Native DIMACS IDs: tiles 1..3844, holes 3845..4933, counters 4934..20179. -/
def varCode : Variable → ℕ
  | .place t => slotCode t+1
  | .hole p => 3845+p.val
  | .counter p j => 4934+p.val*14+j.val

theorem slotCode_lt (t : Slot) : slotCode t < 3844 := by
  rcases t with ⟨r,c,a,b⟩
  dsimp [slotCode]
  omega

theorem slotCode_inj : Function.Injective slotCode := by
  rintro ⟨r,c,a,b⟩ ⟨s,d,e,f⟩ h
  dsimp [slotCode] at h
  simp only [Prod.mk.injEq,Fin.ext_iff]
  omega

theorem varCode_inj : Function.Injective varCode := by
  intro u v h
  cases u <;> cases v <;> simp only [varCode] at h
  case place.place a b => exact congrArg Variable.place (slotCode_inj (by omega))
  case place.hole a p => have := slotCode_lt a; omega
  case place.counter a p j => have := slotCode_lt a; omega
  case hole.place p a => have := slotCode_lt a; omega
  case counter.place p j a => have := slotCode_lt a; omega
  case hole.hole p q => congr 1; apply Fin.ext; omega
  case hole.counter => omega
  case counter.hole => omega
  case counter.counter p i q j => congr 1 <;> apply Fin.ext <;> omega

def valuation (x : Slot → Bool) : Variable → Bool
  | .place t => x t
  | .hole p => decide (pointOf p∈selectedHoles x)
  | .counter p j => decide (j.val < prefixCount (encodedHoles x) (p.val+1))

def axisCandidates (n u : ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun a => decide (a.val ≤ u ∧ u < a.val+3))

def slotsAt (p : CellId) : List Slot :=
  let u := (pointOf p).1
  let v := (pointOf p).2
  (axisCandidates 31 u).flatMap fun r => (axisCandidates 31 v).flatMap fun c =>
    (List.finRange 2).flatMap fun a =>
      ((List.finRange 2).filter (fun b => decide (u=r.val+2*a.val ∨ v=c.val+2*b.val))).map fun b =>
        (r,c,a,b)

theorem slotsAt_iff (t : Slot) (p : CellId) : t∈slotsAt p ↔ pointOf p∈slotShape t := by
  rcases t with ⟨r,c,a,b⟩
  have phys := @mem_shape r.val c.val a.val b.val (pointOf p).1 (pointOf p).2 (by omega) (by omega)
  rw [show (pointOf p ∈ slotShape (r,c,a,b)) ↔ _ from phys]
  simp only [slotsAt,axisCandidates,List.mem_flatMap,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨hr,hr'⟩,_,⟨hc,hc'⟩,_,_,hor,rfl,rfl,rfl,rfl⟩
    exact ⟨hr,hr',hc,hc',hor⟩
  · rintro ⟨hr,hr',hc,hc',hor⟩
    exact ⟨r,⟨hr,hr'⟩,c,⟨hc,hc'⟩,a,b,hor,rfl,rfl,rfl,rfl⟩

inductive Primitive
  | cover (p : CellId)
  | conflict (s t : Slot)
  | tileHole (s : Slot) (p : CellId)
  | seed (p : CellId)
  | carry (p : Fin 1088) (j : Fin 14)
  | step (p : Fin 1088) (j : Fin 13)
  | overflow (p : Fin 1088)
  deriving DecidableEq

def Primitive.valid : Primitive → Prop
  | .conflict s t => s≠t ∧ ¬ Disjoint (slotShape s) (slotShape t)
  | .tileHole s p => pointOf p∈slotShape s
  | _ => True

def Primitive.clause : Primitive → CNF.Clause Variable
  | .cover p => ((slotsAt p).map fun s => (Variable.place s,true)) ++ [(.hole p,true)]
  | .conflict s t => [(.place s,false),(.place t,false)]
  | .tileHole s p => [(.place s,false),(.hole p,false)]
  | .seed p => [(.hole p,false),(.counter p 0,true)]
  | .carry p j => [(.counter p.castSucc j,false),(.counter p.succ j,true)]
  | .step p j => [(.hole p.succ,false),(.counter p.castSucc j.castSucc,false),
      (.counter p.succ j.succ,true)]
  | .overflow p => [(.hole p.succ,false),(.counter p.castSucc 13,false)]

theorem Primitive.physical (q : Primitive) (good : q.valid) {x : Slot → Bool}
    (comp : compatible x) (small : (selectedHoles x).card ≤ 14) :
    q.clause.eval (valuation x)=true := by
  have cap : (encodedHoles x).card ≤ 14 := by rwa [encodedHoles_card]
  cases q with
  | cover p =>
    by_cases hp : pointOf p∈selectedHoles x
    · apply List.any_eq_true.mpr
      refine ⟨(Variable.hole p,true),?_,by simp [valuation,hp]⟩
      exact List.mem_append_right _ (by simp)
    · have mem : pointOf p∈selectedCover x := by
        by_contra hc
        exact hp (Finset.mem_sdiff.mpr ⟨point_inside p,hc⟩)
      obtain ⟨t,ht,pt⟩ := Finset.mem_biUnion.mp mem
      have on : x t=true := by simpa [active] using ht
      apply List.any_eq_true.mpr
      refine ⟨(Variable.place t,true),?_,by simp [valuation,on]⟩
      exact List.mem_append_left _ (List.mem_map.mpr ⟨t,(slotsAt_iff t p).mpr pt,rfl⟩)
  | conflict s t =>
    obtain ⟨ne,clash⟩ := good
    by_cases hs : x s=true <;> by_cases ht : x t=true
    · have a : s∈active x := by simp [active,hs]
      have b : t∈active x := by simp [active,ht]
      exact False.elim (clash (comp a b ne))
    all_goals simp [Primitive.clause,valuation,hs,ht]
  | tileHole s p =>
    by_cases hs : x s=true <;> by_cases hp : pointOf p∈selectedHoles x
    · have cov : pointOf p∈selectedCover x :=
        Finset.mem_biUnion.mpr ⟨s,by simp [active,hs],good⟩
      exact False.elim ((Finset.mem_sdiff.mp hp).2 cov)
    all_goals simp [Primitive.clause,valuation,hs,hp]
  | seed p =>
    by_cases hp : pointOf p∈selectedHoles x
    · have h := counter_seed (encodedHoles x) p.val ((mem_encodedHoles x p).mpr hp)
      simpa [Primitive.clause,valuation,hp] using h
    · simp [Primitive.clause,valuation,hp]
  | carry p j =>
    by_cases h : j.val < prefixCount (encodedHoles x) (p.val+1)
    · have next := counter_carry (encodedHoles x) (p.val+1) j.val h
      simp [Primitive.clause,valuation,h,next]
    · simp [Primitive.clause,valuation,h]
  | step p j =>
    by_cases hp : pointOf p.succ∈selectedHoles x
    · by_cases h : j.val < prefixCount (encodedHoles x) (p.val+1)
      · have yes : p.val+1 ∈ encodedHoles x := (mem_encodedHoles x p.succ).mpr hp
        have next := counter_step (encodedHoles x) (p.val+1) j.val yes h
        simp [Primitive.clause,valuation,hp,h,next]
      · simp [Primitive.clause,valuation,hp,h]
    · simp [Primitive.clause,valuation,hp]
  | overflow p =>
    by_cases hp : pointOf p.succ∈selectedHoles x
    · have yes : p.val+1 ∈ encodedHoles x := (mem_encodedHoles x p.succ).mpr hp
      have no := counter_overflow (encodedHoles x) cap (p.val+1) yes
      simp [Primitive.clause,valuation,hp,no]
    · simp [Primitive.clause,valuation,hp]

def formula (qs : List Primitive) : CNF Variable := ⟨(qs.map Primitive.clause).toArray⟩

theorem formula_physical (qs : List Primitive) (good : ∀ q∈qs,q.valid)
    {x : Slot → Bool} (comp : compatible x) (small : (selectedHoles x).card ≤ 14) :
    (formula qs).eval (valuation x)=true := by
  simp only [formula,CNF.eval,List.all_toArray,List.all_eq_true,List.mem_map]
  rintro c ⟨q,hq,rfl⟩
  exact q.physical (good q hq) comp small

/-- Any refuted list of valid baseline clauses suffices for the exact root disproof.
No complete input-clause enumeration or proof trace is asserted by this theorem. -/
theorem disproof_of_unsat (qs : List Primitive) (good : ∀ q∈qs,q.valid)
    (unsat : ((formula qs).relabel varCode).Unsat) :
    ¬ (type_of% @OMA.S_oeis_a214294.main) := by
  apply disproof_of_finite_bound
  intro x comp
  by_contra! small
  have sat := formula_physical qs good comp small
  have u := (CNF.unsat_relabel_iff (f:=formula qs) (r:=varCode)
    (fun _ _ eq => varCode_inj eq)).mp unsat
  simpa [sat] using u (valuation x)

end Packing33Pilot


/-!
Adapted from lania980's kernel-checked SparseRup.lean, pinned release
974ab30ad358e7546d99539d1fcaf341867a228d. This version accepts an arbitrary
clause function, so initial clauses may be generated from proved geometry
rather than duplicated as data. Literal, length and hint fields are 16, 16,
and 24 bits. No proof trace or successful check is assumed to exist.
-/

open Std.Sat
namespace Packing33Pilot.Rup
abbrev Lit := ℕ × Bool
abbrev Clause := CNF.Clause ℕ

def opposite (l : Lit) : Lit := (l.1,!l.2)

def unpack (width : Nat) (word : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (word % (2^width)) :: unpack width (word >>> width) n

def decodeLits (word length : Nat) : Clause :=
  (unpack 16 word length).map fun x => (x/2,x%2==1)


inductive Table where
  | page (width data : Nat)
  | packed (w ends data : Nat)
  | fork (l r : Table)

def Table.fetch : Table → Nat → Nat → Nat
  | .page w data, _, off => (data >>> (off*w)) % (2^w)
  | .packed w ends data, _, off =>
    let a := (ends >>> (off*w)) % (2^w)
    let b := (ends >>> ((off+1)*w)) % (2^w)
    (data >>> a) % (2^(b-a))
  | .fork l r, k, off => if k%2=0 then l.fetch (k/2) off else r.fetch (k/2) off

def Table.get (t : Table) (i : Nat) := t.fetch (i/8) (i%8)
def readNibble : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | fuel+1, w =>
    if w%16 < 8 then (w%8,w/16) else
      let (a,tail) := readNibble fuel (w/16)
      (w%8+8*a,tail)

def readFields : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w =>
    let (v,tail) := readNibble 8 w
    v :: readFields n tail

def undelta : List Nat → Nat → List Nat
  | [], _ => []
  | a::as, prev =>
    let next := prev+a
    next :: undelta as next

def unzigzag : List Nat → Nat → List Nat
  | [], _ => []
  | a::as, prev =>
    let next := if a%2=0 then prev+a/2 else prev-(a/2+1)
    next :: unzigzag as next

def clauseAt (t : Table) (i : Nat) : Clause :=
  let n := t.get i
  (undelta (readFields (n%65536) (n/65536)) 0).map fun k => (k/2,k%2==1)

def hintsAt (t : Table) (i : Nat) : List Nat :=
  let n := t.get i
  unzigzag (readFields (n%65536) (n/65536)) i

def bit (l : Lit) := 2*l.1+(if l.2 then 1 else 0)
theorem bit_inj : Function.Injective bit := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  cases s <;> cases t <;> simp_all [bit] <;> omega

def mark (s : Nat) (l : Lit) := s ||| 2^(bit l)
def start : List Lit → Nat
  | [] => 0
  | l::ls => mark (start ls) l

def go (db : Nat→Clause) (limit : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | i::rest, s =>
    if i < limit then
      match (db i).filter (fun l => !(s.testBit (bit l))) with
      | [] => true
      | [l] => go db limit rest (mark s (opposite l))
      | _::_::_ => false
    else false

def denied (v : Nat→Bool) (s : Nat) := ∀ l : Lit, s.testBit (bit l)=true → v l.1≠l.2

theorem denied_mark {v : Nat→Bool} {s : Nat} (h : denied v s) {l : Lit} (hl : v l.1 ≠ l.2) :
    denied v (mark s l) := by
  intro t ht
  simp only [mark,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ht
  rcases ht with prev|same
  · exact h t prev
  · have eq := bit_inj same
    simpa [←eq] using hl

theorem denied_start {v : Nat→Bool} {c : Clause} (h : ∀ l∈c,v l.1≠l.2) : denied v (start c) := by
  induction c with
  | nil => simp [start,denied]
  | cons a t ih =>
    apply denied_mark (ih (fun l hl => h l (by simp [hl])))
    exact h _ (by simp)

theorem go_sound (db : Nat→Clause) (limit : Nat) (v : Nat→Bool)
    (sat : ∀ i < limit,(db i).eval v=true) (hs : List Nat) (s : Nat) (no : denied v s)
    (ok : go db limit hs s=true) : False := by
  induction hs generalizing s with
  | nil => simp [go] at ok
  | cons i rest ih =>
    by_cases hi : i < limit
    · obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (sat i hi)
      have ev : v l.1=l.2 := by simpa using yes
      have free : s.testBit (bit l)=false := by
        cases h : s.testBit (bit l) with
        | false => rfl
        | true => exact False.elim (no l h ev)
      have hm : l∈((db i).filter (fun a => !(s.testBit (bit a)))) := by simp [hl,free]
      simp only [go,if_pos hi] at ok
      generalize he : (List.filter _ (db i))=left at hm ok
      cases left with
      | nil => simp at hm
      | cons a tail =>
        cases tail with
        | nil =>
          have eq : l=a := by simpa using hm
          subst a
          exact ih _ (denied_mark no (by simp [opposite,ev])) ok
        | cons b bs => simp at ok
    · simp [go,hi] at ok

def validStep (db : Nat → Clause) (trace : Table) (i : Nat) : Bool :=
  go db i (hintsAt trace i) (start (db i))

theorem validStep_sound {db : Nat → Clause} {trace : Table} {i : Nat} (good : validStep db trace i=true)
    (v : Nat→Bool) (h : ∀ j < i,(db j).eval v=true) : (db i).eval v=true := by
  by_contra fail
  apply go_sound _ _ v h _ _ _ good
  apply denied_start
  intro l hl eq
  exact fail (List.any_eq_true.mpr ⟨l,hl,by simpa using eq⟩)

def scan (p : Nat→Bool) (from_ : Nat) : Nat → Bool
  | 0 => true
  | k+1 => p from_ && scan p (from_+1) k

theorem scan_at {p : Nat→Bool} {a k i : Nat} (ok : scan p a k=true) (lo : a ≤ i) (hi : i < a+k) :
    p i=true := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    by_cases e : a=i
    · simpa [e] using first
    · exact ih rest (by omega) (by omega)

theorem scan_append {p : Nat→Bool} {a k l : Nat} (h : scan p a k=true)
    (g : scan p (a+k) l=true) : scan p a (k+l)=true := by
  induction k generalizing a with
  | zero => simpa using g
  | succ k ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
    rw [Nat.succ_add,scan,Bool.and_eq_true_iff]
    exact ⟨first,ih rest (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using g)⟩

def Impossible (d : Nat → Clause) (m : Nat) := ∀ v : Nat→Bool, (∀ i < m,(d i).eval v=true) → False

theorem impossible {db : Nat → Clause} {trace : Table} {m count : Nat} (ran : scan (validStep db trace) m count=true)
    (last : db (m+count-1)=[]) (nonzero : 0 < count) : Impossible db m := by
  intro v init
  have loop : ∀ i, i < m+count → (db i).eval v=true := by
    intro i; induction i using Nat.strong_induction_on with
    | h i inner =>
      intro limit
      by_cases h : i < m
      · exact init _ h
      · apply validStep_sound (db:=db) (trace:=trace) (scan_at ran (i:=i) (by omega) limit) v
        intro j hj; exact inner j hj (by omega)
  have end_ := loop (m+count-1) (by omega)
  simp [last,CNF.Clause.eval] at end_

end Packing33Pilot.Rup


/-! Conditional end-to-end interface for a still-missing size-33 RUP proof.
Input clauses are generated from sound physical primitives. Only the derived
clauses and propagation hints need certificate data. -/

open Std.Sat

namespace Packing33Pilot.Rup

def database (tags : Nat → Primitive) (inputCount : Nat) (derived : Table) : Nat → Clause :=
  fun i => if i < inputCount then ((tags i).clause).relabel varCode
    else clauseAt derived (i-inputCount)

theorem unsatMapped (tags : Nat → Primitive) {db : Nat → Clause} {m : Nat}
    (agree : ∀ i < m, ((tags i).clause).relabel varCode = db i)
    (bad : Impossible db m) :
    ((formula ((List.range m).map tags)).relabel varCode).Unsat := by
  intro v
  let f : CNF Variable := formula ((List.range m).map tags)
  change (f.relabel varCode).eval v=false
  cases e : (f.relabel varCode).eval v with
  | false => rfl
  | true =>
    apply False.elim (bad v _)
    intro i hi
    rw [←agree i hi]
    have hq : tags i ∈ (List.range m).map tags :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    have hcl : (tags i).clause ∈ f.clauses := by
      exact List.mem_toArray.mpr (List.mem_map.mpr ⟨_,hq,rfl⟩)
    have hm : ((tags i).clause).relabel varCode ∈ (f.relabel varCode).clauses :=
      Array.mem_map.mpr ⟨_,hcl,rfl⟩
    obtain ⟨id,hid,eq⟩ := Array.mem_iff_getElem.mp hm
    rw [←eq]
    exact Array.all_eq_true.mp e id hid

/-- The certificate data and all successful-check premises remain explicit.
This theorem neither supplies nor assumes an unverified proof by an axiom. -/
theorem disproof_of_checked_trace (tags : Nat → Primitive) (inputCount count : Nat)
    (derived trace : Table)
    (inputs : ∀ i < inputCount, (tags i).valid)
    (steps : scan (validStep (database tags inputCount derived) trace) inputCount count=true)
    (last : database tags inputCount derived (inputCount+count-1)=[])
    (positive : 0 < count) :
    ¬ (type_of% @OMA.S_oeis_a214294.main) := by
  apply disproof_of_unsat ((List.range inputCount).map tags)
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    exact inputs i (List.mem_range.mp hi)
  · apply unsatMapped tags (db := database tags inputCount derived)
    · intro i hi
      simp [database,hi]
    · exact impossible steps last positive

end Packing33Pilot.Rup

namespace Packing33Pilot

def cellOfCode (n : ℕ) : CellId := ⟨n % 1089, Nat.mod_lt _ (by decide)⟩
def slotOfCode (n : ℕ) : Slot :=
  (⟨(n/124)%31,Nat.mod_lt _ (by decide)⟩, ⟨(n/4)%31,Nat.mod_lt _ (by decide)⟩,
   ⟨(n/2)%2,Nat.mod_lt _ (by decide)⟩, ⟨n%2,Nat.mod_lt _ (by decide)⟩)
def shortCell (n : ℕ) : Fin 1088 := ⟨n%1088,Nat.mod_lt _ (by decide)⟩
def stage14 (n : ℕ) : Fin 14 := ⟨n%14,Nat.mod_lt _ (by decide)⟩
def stage13 (n : ℕ) : Fin 13 := ⟨n%13,Nat.mod_lt _ (by decide)⟩

def unpackTag (n : ℕ) : Primitive :=
  let u := n/8%8192
  let v := n/65536
  match n%8 with
  | 0 => .cover (cellOfCode u)
  | 1 => .conflict (slotOfCode u) (slotOfCode v)
  | 2 => .tileHole (slotOfCode u) (cellOfCode v)
  | 3 => .seed (cellOfCode u)
  | 4 => .carry (shortCell u) (stage14 v)
  | 5 => .step (shortCell u) (stage13 v)
  | _ => .overflow (shortCell u)

instance (q : Primitive) : Decidable q.valid := by
  cases q <;> unfold Primitive.valid <;> infer_instance

def checkedTag (n : ℕ) : Primitive :=
  if (unpackTag n).valid then unpackTag n else .cover 0

theorem checkedTag_valid (n : ℕ) : (checkedTag n).valid := by
  unfold checkedTag
  split
  next h => exact h
  next => trivial

end Packing33Pilot

open Std.Sat
namespace Packing33Pilot
open Rup

def cornerPoint (mode pos : ℕ) : CellId :=
  let r := pos/9
  let c := pos%9
  let r := if mode/2%2=1 then 32-r else r
  let c := if mode%2=1 then 32-c else c
  cellOfCode (33*r+c)

def localSlotKey (mode : ℕ) (t : Slot) : ℕ :=
  let r := if mode/2%2=1 then 30-t.1.val else t.1.val
  let c := if mode%2=1 then 30-t.2.1.val else t.2.1.val
  let a := if mode/2%2=1 then 1-t.2.2.1.val else t.2.2.1.val
  let b := if mode%2=1 then 1-t.2.2.2.val else t.2.2.2.val
  ((r*31+c)*2+a)*2+b

def localConflict (s t : Slot) : Bool :=
  if s.1.val+2 < t.1.val ∨ t.1.val+2 < s.1.val ∨
      s.2.1.val+2 < t.2.1.val ∨ t.2.1.val+2 < s.2.1.val then false
  else decide ((Primitive.conflict s t).valid)

theorem localConflict_off {x : Slot → Bool} (comp : compatible x) {s t : Slot}
    (hs : x s=true) (ht : x t=true) : localConflict s t=false := by
  unfold localConflict
  split
  next => rfl
  next =>
    apply decide_eq_false
    rintro ⟨ne,bad⟩
    exact bad (comp (by simpa [active] using hs) (by simpa [active] using ht) ne)

def localChoices (mode : ℕ) (p : CellId) (placed : List Slot) : List Slot :=
  ((slotsAt p).filter fun t => !(placed.any fun s => localConflict s t)).mergeSort
    (fun s t => decide (localSlotKey mode s ≤ localSlotKey mode t))

theorem localChoices_mem {x : Slot → Bool} (comp : compatible x) {placed : List Slot}
    (hs : ∀ s∈placed,x s=true) {p : CellId} (coveredP : pointOf p ∉ selectedHoles x) (mode : ℕ) :
    ∃ t ∈ localChoices mode p placed, x t=true := by
  have coverP : pointOf p ∈ selectedCover x := by
    by_contra h
    exact coveredP (Finset.mem_sdiff.mpr ⟨point_inside p,h⟩)
  obtain ⟨t,ton,ht⟩ := Finset.mem_biUnion.mp coverP
  have yes : x t=true := by simpa [active] using ton
  refine ⟨t,?_,yes⟩
  unfold localChoices
  apply (List.mergeSort_perm ..).mem_iff.mpr
  apply List.mem_filter.mpr
  refine ⟨(slotsAt_iff t p).mpr ht,?_⟩
  have none : (placed.any fun s => localConflict s t) = false := by
    apply List.any_eq_false.mpr
    intro s member
    simp [localConflict_off comp (hs s member) yes]
  simp [none]

def localCheck (mode : ℕ) (target : List CellId) (tree : Table) :
    ℕ → ℕ → List Slot → Bool
  | 0, _, _ => false
  | fuel+1, index, placed =>
    let row := tree.get index
    let p := cornerPoint mode (row%128)
    decide (p∈target) &&
      ((localChoices mode p placed).zipIdx.all fun v =>
        localCheck mode target tree fuel (row/128+v.2) (v.1::placed))

theorem localCheck_sound (mode : ℕ) (target : List CellId) (tree : Table)
    (fuel index : ℕ) (placed : List Slot) {x : Slot → Bool} (comp : compatible x)
    (hs : ∀ s∈placed,x s=true) (coveredTarget : ∀ p∈target,pointOf p ∉ selectedHoles x)
    (closed : localCheck mode target tree fuel index placed=true) : False := by
  induction fuel generalizing index placed with
  | zero => simp [localCheck] at closed
  | succ k ih =>
    obtain ⟨hp,hsub⟩ := Bool.and_eq_true_iff.mp closed
    let row := tree.get index
    let p := cornerPoint mode (row%128)
    have inside : p∈target := of_decide_eq_true hp
    obtain ⟨t,ht,on⟩ := localChoices_mem comp hs (coveredTarget p inside) mode
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ht
    have inPair : (t,j) ∈ (localChoices mode p placed).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr hj
    have good := List.all_eq_true.mp hsub (t,j) inPair
    apply ih (row/128+j) (t::placed) _ good
    intro s ss
    rcases List.mem_cons.mp ss with rfl | old
    · exact on
    · exact hs s old

def cutClause (target : List CellId) : CNF.Clause Variable :=
  target.map fun p => (Variable.hole p,true)

theorem cutClause_physical (mode : ℕ) (target : List CellId) (tree : Table) (fuel root : ℕ)
    (ok : localCheck mode target tree fuel root []=true) (x : Slot → Bool) (comp : compatible x) :
    (cutClause target).eval (valuation x)=true := by
  by_contra fail
  apply localCheck_sound mode target tree fuel root [] comp (by simp) _ ok
  intro p hp hole
  apply fail
  apply List.any_eq_true.mpr
  exact ⟨(.hole p,true),List.mem_map.mpr ⟨p,hp,rfl⟩,by simp [valuation,hole]⟩

end Packing33Pilot

open Std.Sat
namespace Packing33Pilot.Rup

structure PhysicalRule where
  clause : CNF.Clause Variable
  sound : ∀ x, compatible x → (selectedHoles x).card ≤ 14 → clause.eval (valuation x)=true

def tagRule (n : ℕ) : PhysicalRule :=
  ⟨(checkedTag n).clause, fun _ c h => (checkedTag n).physical (checkedTag_valid n) c h⟩

def cutRule (mode : ℕ) (target : List CellId) (tree : Table) (fuel root : ℕ)
    (ok : localCheck mode target tree fuel root []=true) : PhysicalRule :=
  ⟨cutClause target,fun x c _ => cutClause_physical mode target tree fuel root ok x c⟩

def ruleDatabase (rules : Nat → PhysicalRule) (m : Nat) (learned : Table) (i : Nat) : Clause :=
  if i < m then (rules i).clause.relabel varCode else clauseAt learned (i-m)

theorem disproof_of_rules (rules : Nat → PhysicalRule) (m n : Nat) (learned hints : Table)
    (steps : scan (validStep (ruleDatabase rules m learned) hints) m n=true)
    (last : ruleDatabase rules m learned (m+n-1)=[]) (positive : 0 < n) :
    ¬ (type_of% @OMA.S_oeis_a214294.main) := by
  apply disproof_of_finite_bound
  intro x comp
  by_contra! small
  let v : Nat → Bool := Function.extend varCode (valuation x) (fun _ => false)
  have lift : v ∘ varCode = valuation x := by
    funext w
    change Function.extend varCode (valuation x) (fun _ : Nat => false) (varCode w) = valuation x w
    exact varCode_inj.extend_apply (valuation x) (fun _ : Nat => false) w
  apply impossible steps last positive v
  intro i hi
  rw [ruleDatabase,if_pos hi,CNF.Clause.eval_relabel,lift]
  exact (rules i).sound x comp small

end Packing33Pilot.Rup

/-! The q2552/p00 instance uses four disjoint 16-by-16 counters and fixed
NW/SE hole pairs. Its auxiliary IDs do not use the unrestricted counter
valuation above. This interface describes only that specific case. -/
namespace Packing33Pilot.P00
open Std.Sat

def regionPoint (q : Fin 4) (i : Nat) : Cell :=
  ((if q.val < 2 then 0 else 17) + i / 16,
   (if q.val % 2 = 0 then 0 else 17) + i % 16)

def regionHoles (x : Slot → Bool) (q : Fin 4) : Finset Nat :=
  (Finset.range 256).filter fun i => regionPoint q i ∈ selectedHoles x

def cap (q : Fin 4) : Nat := if q.val = 0 ∨ q.val = 3 then 2 else 5

def Signature (x : Slot → Bool) : Prop :=
  (∀ q, (regionHoles x q).card ≤ cap q) ∧
  (∀ p ∈ selectedHoles x, p.1 ≠ 16 ∧ p.2 ≠ 16) ∧
  (∀ p : Cell, ((p.1 < 16 ∧ p.2 < 16) ∨ (16 < p.1 ∧ 16 < p.2)) →
    (p ∈ selectedHoles x ↔ p = (2,3) ∨ p = (3,0) ∨ p = (30,29) ∨ p = (29,32)))

def localCounter (x : Slot → Bool) (q : Fin 4) (offset : Nat) : Bool :=
  decide (offset % cap q < prefixCount (regionHoles x q) (offset / cap q + 1))

def dimacsValue (x : Slot → Bool) (id : Nat) : Bool :=
  if id = 0 then false
  else if id ≤ 3844 then x (slotOfCode (id - 1))
  else if id ≤ 4933 then decide (pointOf (cellOfCode (id - 3845)) ∈ selectedHoles x)
  else if id < 5446 then localCounter x 0 (id - 4934)
  else if id < 6726 then localCounter x 1 (id - 5446)
  else if id < 8006 then localCounter x 2 (id - 6726)
  else if id ≤ 8517 then localCounter x 3 (id - 8006)
  else false

/-- Input semantics, all checked additions, and an empty last clause would
exclude only the q2552/p00 signature. -/
theorem exclude_of_checked_trace {db : Nat → Rup.Clause} {hints : Rup.Table} {m n : Nat}
    (inputs : ∀ x, compatible x → Signature x → ∀ i < m, (db i).eval (dimacsValue x)=true)
    (steps : Rup.scan (Rup.validStep db hints) m n=true)
    (last : db (m+n-1)=[]) (positive : 0 < n) :
    ¬ ∃ x, compatible x ∧ Signature x := by
  rintro ⟨x,compatibleX,signatureX⟩
  exact Rup.impossible steps last positive (dimacsValue x) (inputs x compatibleX signatureX)

end Packing33Pilot.P00

/-! This kernel pilot replays actual p00 addition 213590. Its original hints
187688, 187745, 190061 are two placement conflicts and the cover of cell
(32,0). The three DIMACS rows are given dense IDs 0, 1, 2. -/
namespace Packing33Pilot.Rup

def sampleRule : Nat → Primitive
  | 0 => .conflict (slotOfCode 3598) (slotOfCode 3722)
  | 1 => .conflict (slotOfCode 3598) (slotOfCode 3723)
  | _ => .cover (cellOfCode 1056)

def sampleDb : Nat → Clause
  | 0 => [(3599,false),(3723,false)]
  | 1 => [(3599,false),(3724,false)]
  | 2 => [(3721,true),(3723,true),(3724,true),(4901,true)]
  | 3 => [(3599,false),(3721,true),(4901,true)]
  | _ => []

private def sampleHints : Table := (.packed 5 0x1ad6b5a00000 0x2250003)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem sample_input_valid : ∀ i : Fin 3, (sampleRule i.val).valid := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem sample_input_identity :
    ∀ i : Fin 3, (sampleRule i.val).clause.relabel varCode = sampleDb i.val := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem checked_p00_step_213590 : validStep sampleDb sampleHints 3 = true := by
  decide +kernel

theorem p00_step_213590_physical (x : Slot → Bool) (comp : compatible x)
    (small : (selectedHoles x).card ≤ 14) :
    (sampleDb 3).eval (Function.extend varCode (valuation x) (fun _ => false)) = true := by
  let v : Nat → Bool := Function.extend varCode (valuation x) (fun _ => false)
  have lift : v ∘ varCode = valuation x := by
    funext w
    change Function.extend varCode (valuation x) (fun _ : Nat => false) (varCode w) = valuation x w
    exact varCode_inj.extend_apply (valuation x) (fun _ : Nat => false) w
  apply validStep_sound checked_p00_step_213590 v
  intro j hj
  let i : Fin 3 := ⟨j,hj⟩
  have same : (sampleRule j).clause.relabel varCode = sampleDb j := sample_input_identity i
  rw [←same,CNF.Clause.eval_relabel,lift]
  exact (sampleRule j).physical (sample_input_valid i) comp small

end Packing33Pilot.Rup


/-! A propagation proposal may be produced by arbitrary ordinary computation.
The accepted implication still follows from the independent kernel RUP checker
in the pinned Compact33 module. This small control performs a linear search
for each next useful clause. The full native benchmark uses watched literals. -/
namespace Packing33Pilot.Rup.HintFree
open Std.Sat

inductive Event where
  | clash (id : Nat)
  | unit (id : Nat) (lit : Lit)

def event (db : Nat → Clause) (s : Nat) : Nat → Nat → Option Event
  | _, 0 => none
  | i, k+1 =>
    match (db i).filter (fun l => !(s.testBit (bit l))) with
    | [] => some (.clash i)
    | [l] =>
      if s.testBit (bit (opposite l)) then event db s (i+1) k
      else some (.unit i l)
    | _::_::_ => event db s (i+1) k

def propose (db : Nat → Clause) (limit : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, s =>
    match event db s 0 limit with
    | none => []
    | some (.clash i) => [i]
    | some (.unit i l) => i :: propose db limit fuel (mark s (opposite l))

def verified (db : Nat → Clause) (limit fuel : Nat) : Bool :=
  let s := start (db limit)
  go db limit (propose db limit fuel s) s

theorem verified_sound {db : Nat → Clause} {i fuel : Nat} (ok : verified db i fuel = true)
    (v : Nat → Bool) (inputs : ∀ j < i, (db j).eval v = true) :
    (db i).eval v = true := by
  by_contra fail
  apply go_sound _ _ v inputs _ _ _ ok
  apply denied_start
  intro l hl eq
  exact fail (List.any_eq_true.mpr ⟨l,hl,by simpa using eq⟩)

def fromRows (rows : Array Clause) (i : Nat) : Clause := rows[i]?.getD []

/- Input source IDs in increasing order: 187688, 187745, 190061. -/
private def db213590 := fromRows #[
  [(3599,false),(3723,false)],
  [(3599,false),(3724,false)],
  [(3721,true),(3723,true),(3724,true),(4901,true)],
  [(3599,false),(3721,true),(4901,true)]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem replays213590 : verified db213590 3 4 = true := by
  decide +kernel

/- Input source IDs in increasing order: 204924, 209083, 209088, 209093, 209094, 209095, 209097, 209098, 209107, 209113, 209119, 209122, 209123, 209203, 209280, 209308. -/
private def db209395 := fromRows #[
  [(515,true),(508,true),(513,true),(268,true),(382,true),(384,true),(389,true),(391,true),(260,true),(259,true),(505,true),(506,true),(510,true),(267,true),(514,true),(509,true)],
  [(515,false),(993,true)],
  [(508,false)],
  [(391,false)],
  [(384,false)],
  [(382,false)],
  [(267,false)],
  [(260,false)],
  [(389,false)],
  [(268,false)],
  [(259,false)],
  [(506,false)],
  [(505,false)],
  [(513,false),(993,true)],
  [(510,false)],
  [(509,false)],
  [(993,true),(514,true)]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem replays209395 : verified db209395 16 17 = true := by
  decide +kernel

/- Input source IDs in increasing order: 197565, 197570, 197576, 197577, 197587, 197588, 197598, 197599, 197609, 197610, 197620, 197621, 197631, 197632, 197642, 197643, 197653, 197654, 197664, 197665, 197675, 197676, 197686, 197687, 197697, 197698, 197708, 197709, 197719, 197720, 197735, 197736, 197742, 197743, 197753, 197754, 197764, 197765, 197775, 197776, 197786, 197787, 197797, 197798, 197808, 197809, 197819, 197820, 197830, 197831, 197841, 197842, 197852, 197853, 197863, 197864, 197874, 197875, 197885, 197886, 197901, 197902, 197913, 213604. -/
private def db213735 := fromRows #[
  [(7773,false),(7778,true)],
  [(4837,false),(7773,false),(7779,true)],
  [(7778,false),(7783,true)],
  [(7779,false),(7784,true)],
  [(7783,false),(7788,true)],
  [(7784,false),(7789,true)],
  [(7788,false),(7793,true)],
  [(7789,false),(7794,true)],
  [(7793,false),(7798,true)],
  [(7794,false),(7799,true)],
  [(7798,false),(7803,true)],
  [(7799,false),(7804,true)],
  [(7803,false),(7808,true)],
  [(7804,false),(7809,true)],
  [(7808,false),(7813,true)],
  [(7809,false),(7814,true)],
  [(7813,false),(7818,true)],
  [(7814,false),(7819,true)],
  [(7818,false),(7823,true)],
  [(7819,false),(7824,true)],
  [(7823,false),(7828,true)],
  [(7824,false),(7829,true)],
  [(7828,false),(7833,true)],
  [(7829,false),(7834,true)],
  [(7833,false),(7838,true)],
  [(7834,false),(7839,true)],
  [(7838,false),(7843,true)],
  [(7839,false),(7844,true)],
  [(7843,false),(7848,true)],
  [(7844,false),(7849,true)],
  [(4869,false),(7848,false),(7854,true)],
  [(4869,false),(7849,false),(7855,true)],
  [(7854,false),(7859,true)],
  [(7855,false),(7860,true)],
  [(7859,false),(7864,true)],
  [(7860,false),(7865,true)],
  [(7864,false),(7869,true)],
  [(7865,false),(7870,true)],
  [(7869,false),(7874,true)],
  [(7870,false),(7875,true)],
  [(7874,false),(7879,true)],
  [(7875,false),(7880,true)],
  [(7879,false),(7884,true)],
  [(7880,false),(7885,true)],
  [(7884,false),(7889,true)],
  [(7885,false),(7890,true)],
  [(7889,false),(7894,true)],
  [(7890,false),(7895,true)],
  [(7894,false),(7899,true)],
  [(7895,false),(7900,true)],
  [(7899,false),(7904,true)],
  [(7900,false),(7905,true)],
  [(7904,false),(7909,true)],
  [(7905,false),(7910,true)],
  [(7909,false),(7914,true)],
  [(7910,false),(7915,true)],
  [(7914,false),(7919,true)],
  [(7915,false),(7920,true)],
  [(7919,false),(7924,true)],
  [(7920,false),(7925,true)],
  [(4901,false),(7924,false),(7930,true)],
  [(4901,false),(7925,false)],
  [(4902,false),(7930,false)],
  [(4869,false),(4901,false),(4837,true),(4902,true),(4868,true)],
  [(7773,false),(4901,false),(4868,true),(4869,false)]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem replays213735 : verified db213735 64 65 = true := by
  decide +kernel

/- Input source IDs in increasing order: 117923, 124213, 124243, 124265, 130521, 130640, 130659, 130677, 130700, 130703, 130704, 136872, 137022, 137165, 137172, 143265, 149613, 195453, 195464, 195475, 195486, 195497, 195508, 195519, 195530, 195541, 195552, 195563, 195574, 195585, 195596, 195607, 195618, 195629, 195640, 195651, 195662, 195673, 195684, 195695, 195706, 195717, 195728, 195739, 195750, 195761, 195772, 195783, 195794, 195805, 195815, 195816, 195826, 195827, 195837, 195838, 195848, 195849, 195859, 195860, 195870, 195871, 195881, 195882, 195892, 195893, 195903, 195904, 195914, 195915, 195925, 195926, 195936, 195937, 195947, 195948, 195958, 195959, 195969, 195970, 195980, 195981, 195991, 195992, 196002, 196003, 196013, 196014, 196024, 196025, 196035, 196036, 196046, 196047, 196057, 196058, 196068, 196069, 196079, 196080, 196090, 196091, 196101, 196102, 196112, 196113, 196123, 196124, 196139, 196146, 196157, 196168, 196179, 196190, 196201, 196212, 196223, 196234, 196245, 196256, 196267, 196278, 196289, 196300, 213151, 213156, 232235, 234601. -/
private def db234602 := fromRows #[
  [(2481,false),(2487,false)],
  [(2359,false),(2487,false)],
  [(2363,false),(2487,false)],
  [(2487,false),(2605,false)],
  [(2481,true),(2483,true),(2484,true),(2605,true),(2607,true),(2729,true),(2730,true),(2731,true),(4571,true)],
  [(2482,false),(2487,false)],
  [(2483,false),(2487,false)],
  [(2484,false),(2487,false)],
  [(2487,false),(2608,false)],
  [(2487,false),(2729,false)],
  [(2487,false),(2730,false)],
  [(2605,true),(2607,true),(2608,true),(2729,true),(2731,true),(2853,true),(2854,true),(2855,true),(4604,true)],
  [(2607,false),(2857,false)],
  [(2853,false),(2857,false)],
  [(2854,false),(2857,false)],
  [(2731,false),(2857,false)],
  [(2855,false),(2857,false)],
  [(6813,false),(6818,true)],
  [(6818,false),(6823,true)],
  [(6823,false),(6828,true)],
  [(6828,false),(6833,true)],
  [(6833,false),(6838,true)],
  [(6838,false),(6843,true)],
  [(6843,false),(6848,true)],
  [(6848,false),(6853,true)],
  [(6853,false),(6858,true)],
  [(6858,false),(6863,true)],
  [(6863,false),(6868,true)],
  [(6868,false),(6873,true)],
  [(6873,false),(6878,true)],
  [(6878,false),(6883,true)],
  [(6883,false),(6888,true)],
  [(6888,false),(6893,true)],
  [(6893,false),(6898,true)],
  [(6898,false),(6903,true)],
  [(6903,false),(6908,true)],
  [(6908,false),(6913,true)],
  [(6913,false),(6918,true)],
  [(6918,false),(6923,true)],
  [(6923,false),(6928,true)],
  [(6928,false),(6933,true)],
  [(6933,false),(6938,true)],
  [(6938,false),(6943,true)],
  [(6943,false),(6948,true)],
  [(6948,false),(6953,true)],
  [(6953,false),(6958,true)],
  [(6958,false),(6963,true)],
  [(6963,false),(6968,true)],
  [(6968,false),(6973,true)],
  [(6973,false),(6978,true)],
  [(6977,false),(6982,true)],
  [(6978,false),(6983,true)],
  [(6982,false),(6987,true)],
  [(6983,false),(6988,true)],
  [(6987,false),(6992,true)],
  [(6988,false),(6993,true)],
  [(6992,false),(6997,true)],
  [(6993,false),(6998,true)],
  [(6997,false),(7002,true)],
  [(6998,false),(7003,true)],
  [(7002,false),(7007,true)],
  [(7003,false),(7008,true)],
  [(7007,false),(7012,true)],
  [(7008,false),(7013,true)],
  [(7012,false),(7017,true)],
  [(7013,false),(7018,true)],
  [(7017,false),(7022,true)],
  [(7018,false),(7023,true)],
  [(7022,false),(7027,true)],
  [(7023,false),(7028,true)],
  [(7027,false),(7032,true)],
  [(7028,false),(7033,true)],
  [(7032,false),(7037,true)],
  [(7033,false),(7038,true)],
  [(7037,false),(7042,true)],
  [(7038,false),(7043,true)],
  [(7042,false),(7047,true)],
  [(7043,false),(7048,true)],
  [(7047,false),(7052,true)],
  [(7048,false),(7053,true)],
  [(7052,false),(7057,true)],
  [(7053,false),(7058,true)],
  [(7057,false),(7062,true)],
  [(7058,false),(7063,true)],
  [(7062,false),(7067,true)],
  [(7063,false),(7068,true)],
  [(7067,false),(7072,true)],
  [(7068,false),(7073,true)],
  [(7072,false),(7077,true)],
  [(7073,false),(7078,true)],
  [(7077,false),(7082,true)],
  [(7078,false),(7083,true)],
  [(7082,false),(7087,true)],
  [(7083,false),(7088,true)],
  [(7087,false),(7092,true)],
  [(7088,false),(7093,true)],
  [(7092,false),(7097,true)],
  [(7093,false),(7098,true)],
  [(7097,false),(7102,true)],
  [(7098,false),(7103,true)],
  [(7102,false),(7107,true)],
  [(7103,false),(7108,true)],
  [(7107,false),(7112,true)],
  [(7108,false),(7113,true)],
  [(7112,false),(7117,true)],
  [(7113,false),(7118,true)],
  [(7117,false),(7122,true)],
  [(7118,false),(7123,true)],
  [(4571,false),(7122,false),(7128,true)],
  [(7128,false),(7133,true)],
  [(7133,false),(7138,true)],
  [(7138,false),(7143,true)],
  [(7143,false),(7148,true)],
  [(7148,false),(7153,true)],
  [(7153,false),(7158,true)],
  [(7158,false),(7163,true)],
  [(7163,false),(7168,true)],
  [(7168,false),(7173,true)],
  [(7173,false),(7178,true)],
  [(7178,false),(7183,true)],
  [(7183,false),(7188,true)],
  [(7188,false),(7193,true)],
  [(7193,false),(7198,true)],
  [(7198,false),(7203,true)],
  [(4604,false),(7203,false)],
  [(4571,false),(7123,false)],
  [(2481,true),(2359,true),(2363,true),(2483,true),(2482,true),(6977,true),(6813,true)],
  [(2857,true),(2487,false),(3106,true)],
  [(2487,false),(3106,true)]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem replays234602 : verified db234602 128 129 = true := by
  decide +kernel

end Packing33Pilot.Rup.HintFree


/-! The arithmetic part of the complete cap decomposition.
The variables count holes in the nine regions cut by the middle row and column.
No geometric cap bound or finite exclusion is postulated by these lemmas. -/
namespace Packing33Pilot.Budget

structure Counts where
  nw : Nat
  north : Nat
  ne : Nat
  west : Nat
  center : Nat
  east : Nat
  sw : Nat
  south : Nat
  se : Nat

def total (q : Counts) : Nat :=
  q.nw + q.north + q.ne + q.west + q.center + q.east + q.sw + q.south + q.se

def cornersAtLeastTwo (q : Counts) : Prop :=
  2 ≤ q.nw ∧ 2 ≤ q.ne ∧ 2 ≤ q.sw ∧ 2 ≤ q.se

def capsAtLeast (q : Counts) (m : Nat) : Prop :=
  m ≤ q.nw + q.north + q.ne ∧
  m ≤ q.sw + q.south + q.se ∧
  m ≤ q.nw + q.west + q.sw ∧
  m ≤ q.ne + q.east + q.se

def hasCap (q : Counts) (m : Nat) : Prop :=
  q.nw + q.north + q.ne = m ∨
  q.sw + q.south + q.se = m ∨
  q.nw + q.west + q.sw = m ∨
  q.ne + q.east + q.se = m

def sevenShape (q : Counts) : Prop :=
  q.north = 0 ∧ q.west = 0 ∧ q.center = 0 ∧ q.east = 0 ∧ q.south = 0 ∧
  ((q.nw = 2 ∧ q.ne = 5 ∧ q.sw = 5 ∧ q.se = 2) ∨
   (q.nw = 3 ∧ q.ne = 4 ∧ q.sw = 4 ∧ q.se = 3) ∨
   (q.nw = 4 ∧ q.ne = 3 ∧ q.sw = 3 ∧ q.se = 4) ∨
   (q.nw = 5 ∧ q.ne = 2 ∧ q.sw = 2 ∧ q.se = 5))

theorem minimum_at_most_seven (q : Counts) (h : total q = 14) :
    ¬ capsAtLeast q 8 := by
  rcases q with ⟨a,b,c,d,e,f,g,h',i⟩
  dsimp [total, capsAtLeast] at *
  omega

theorem seven_shape (q : Counts) (h : total q = 14)
    (corners : cornersAtLeastTwo q) (caps : capsAtLeast q 7) :
    sevenShape q := by
  rcases q with ⟨a,b,c,d,e,f,g,h',i⟩
  dsimp [total, cornersAtLeastTwo, capsAtLeast, sevenShape] at *
  omega

theorem complete_cap_split (q : Counts) (h : total q = 14)
    (corners : cornersAtLeastTwo q) (caps : capsAtLeast q 5) :
    hasCap q 5 ∨ (capsAtLeast q 6 ∧ hasCap q 6) ∨ sevenShape q := by
  by_cases five : hasCap q 5
  · exact Or.inl five
  · right
    have six : capsAtLeast q 6 := by
      rcases q with ⟨a,b,c,d,e,f,g,h',i⟩
      dsimp [hasCap, capsAtLeast] at *
      omega
    by_cases attained : hasCap q 6
    · exact Or.inl ⟨six, attained⟩
    · right
      apply seven_shape q h corners
      rcases q with ⟨a,b,c,d,e,f,g,h',i⟩
      dsimp [hasCap, capsAtLeast] at *
      omega

end Packing33Pilot.Budget

set_option maxHeartbeats 2000000
#check Packing33Pilot.Budget.complete_cap_split


/-! A cut tree may choose any board cell in its target mask. This supports
lifted masks outside the nine-by-nine region of the older corner decoder. -/
namespace Packing33Pilot
open Std.Sat Rup

abbrev PointTree := Nat → CellId × Nat

/-- The two horizontal arms or the two vertical arms can share a line.
Otherwise any intersection is one horizontal arm crossing one vertical arm. -/
def armOverlap (s t : Slot) : Prop :=
  let sr := s.1.val
  let sc := s.2.1.val
  let tr := t.1.val
  let tc := t.2.1.val
  let sh := sr+2*s.2.2.1.val
  let sv := sc+2*s.2.2.2.val
  let th := tr+2*t.2.2.1.val
  let tv := tc+2*t.2.2.2.val
  (sh = th ∧ sc ≤ tc+2 ∧ tc ≤ sc+2) ∨
  (sv = tv ∧ sr ≤ tr+2 ∧ tr ≤ sr+2) ∨
  (tr ≤ sh ∧ sh < tr+3 ∧ sc ≤ tv ∧ tv < sc+3) ∨
  (sr ≤ th ∧ th < sr+3 ∧ tc ≤ sv ∧ sv < tc+3)

instance (s t : Slot) : Decidable (armOverlap s t) := by
  unfold armOverlap
  infer_instance

theorem armOverlap_iff (s t : Slot) :
    armOverlap s t ↔ ¬ Disjoint (slotShape s) (slotShape t) := by
  rcases s with ⟨sr,sc,sa,sb⟩
  rcases t with ⟨tr,tc,ta,tb⟩
  have hsa := sa.isLt
  have hsb := sb.isLt
  have hta := ta.isLt
  have htb := tb.isLt
  let sm := fun u v => @mem_shape sr.val sc.val sa.val sb.val u v (by omega) (by omega)
  let tm := fun u v => @mem_shape tr.val tc.val ta.val tb.val u v (by omega) (by omega)
  rw [Finset.not_disjoint_iff]
  dsimp only [armOverlap,slotShape]
  constructor
  · intro intersects
    rcases intersects with hh | vv | hv | vh
    · obtain ⟨eq,left,right⟩ := hh
      by_cases le : sc.val ≤ tc.val
      · exact ⟨(sr.val+2*sa.val,tc.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
      · exact ⟨(sr.val+2*sa.val,sc.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
    · obtain ⟨eq,left,right⟩ := vv
      by_cases le : sr.val ≤ tr.val
      · exact ⟨(tr.val,sc.val+2*sb.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
      · exact ⟨(sr.val,sc.val+2*sb.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
    · obtain ⟨left,right,above,below⟩ := hv
      exact ⟨(sr.val+2*sa.val,tc.val+2*tb.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
    · obtain ⟨left,right,above,below⟩ := vh
      exact ⟨(tr.val+2*ta.val,sc.val+2*sb.val),(sm _ _).mpr (by omega),(tm _ _).mpr (by omega)⟩
  · rintro ⟨⟨u,v⟩,insideS,insideT⟩
    obtain ⟨sr0,sr1,sc0,sc1,armS⟩ := (sm u v).mp insideS
    obtain ⟨tr0,tr1,tc0,tc1,armT⟩ := (tm u v).mp insideT
    rcases armS with sh | sv <;> rcases armT with th | tv
    · exact Or.inl ⟨by omega,by omega,by omega⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega⟩))
    · exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)

def armClash (s t : Slot) : Bool := decide (s≠t ∧ armOverlap s t)

theorem armClash_off {x : Slot → Bool} (comp : compatible x) {s t : Slot}
    (hs : x s = true) (ht : x t = true) : armClash s t = false := by
  unfold armClash
  apply decide_eq_false
  rintro ⟨ne,overlap⟩
  exact (armOverlap_iff s t).mp overlap (comp (by simpa [active] using hs)
    (by simpa [active] using ht) ne)

def pointChoices (p : CellId) (placed : List Slot) : List Slot :=
  (slotsAt p).filter fun t => !(placed.any fun s => armClash s t)

theorem pointChoices_mem {x : Slot → Bool} (comp : compatible x) {placed : List Slot}
    (hs : ∀ s∈placed,x s = true) {p : CellId} (coveredP : pointOf p ∉ selectedHoles x) :
    ∃ t ∈ pointChoices p placed, x t = true := by
  have coverP : pointOf p ∈ selectedCover x := by
    by_contra h
    exact coveredP (Finset.mem_sdiff.mpr ⟨point_inside p,h⟩)
  obtain ⟨t,ton,ht⟩ := Finset.mem_biUnion.mp coverP
  have yes : x t = true := by simpa [active] using ton
  refine ⟨t,?_,yes⟩
  unfold pointChoices
  apply List.mem_filter.mpr
  refine ⟨(slotsAt_iff t p).mpr ht,?_⟩
  have none : (placed.any fun s => armClash s t)  =  false := by
    apply List.any_eq_false.mpr
    intro s member
    simp [armClash_off comp (hs s member) yes]
  simp [none]

def pointCheck (target : List CellId) (tree : PointTree) : Nat → Nat → List Slot → Bool
  | 0, _, _ => false
  | fuel+1, i, placed =>
    let row := tree i
    decide (row.1 ∈ target) &&
      ((pointChoices row.1 placed).zipIdx.all fun pair =>
        pointCheck target tree fuel (row.2+pair.2) (pair.1::placed))

theorem pointCheck_sound (target : List CellId) (tree : PointTree)
    (fuel i : Nat) (placed : List Slot) {x : Slot → Bool} (comp : compatible x)
    (activePlaced : ∀ s∈placed, x s=true)
    (coveredTarget : ∀ p∈target, pointOf p ∉ selectedHoles x)
    (checked : pointCheck target tree fuel i placed=true) : False := by
  induction fuel generalizing i placed with
  | zero => simp [pointCheck] at checked
  | succ k ih =>
    obtain ⟨member,children⟩ := Bool.and_eq_true_iff.mp checked
    let row := tree i
    have inside : row.1 ∈ target := of_decide_eq_true member
    obtain ⟨t,ht,on⟩ := pointChoices_mem comp activePlaced (coveredTarget row.1 inside)
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ht
    have pair : (t,j) ∈ (pointChoices row.1 placed).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr hj
    have good := List.all_eq_true.mp children (t,j) pair
    apply ih (row.2+j) (t::placed) _ good
    intro s hs
    rcases List.mem_cons.mp hs with rfl | before
    · exact on
    · exact activePlaced s before

theorem pointCut_physical (target : List CellId) (tree : PointTree) (fuel root : Nat)
    (checked : pointCheck target tree fuel root []=true) (x : Slot → Bool) (comp : compatible x) :
    (cutClause target).eval (valuation x)=true := by
  by_contra fail
  apply pointCheck_sound target tree fuel root [] comp (by simp) _ checked
  intro p hp hole
  apply fail
  apply List.any_eq_true.mpr
  exact ⟨(.hole p,true),List.mem_map.mpr ⟨p,hp,rfl⟩,by simp [valuation,hole]⟩

end Packing33Pilot


/-! Kernel-executable two-watch propagation. The watch cache proposes reason
IDs, but every accepted step is checked again by Rup.go against the original
immutable database. Soundness is independent of the search heuristic. -/
namespace Packing33Pilot.Rup.Watched
open Std.Sat

abbrev Code := Nat

def negateCode (l : Code) : Code := if l%2=0 then l+1 else l-1
def literalCode (l : Lit) : Code := 2*l.1+(if l.2 then 1 else 0)

structure W where
  rows : Array (List Code)
  buckets : Array (List Nat)
  values : Array Nat
  why : Array Nat
  trail : List Code
  todo : List Code
  contradiction : Option Nat

def initial (n : Nat) : W :=
  ⟨#[],Array.replicate (2*n+2) [],Array.replicate (n+1) 0,Array.replicate (n+1) 0,[],[],none⟩

def status (w : W) (l : Code) : Nat :=
  let b := (w.values[l/2]?).getD 0
  if b=0 then 0 else if b=l%2+1 then 2 else 1

def assign (w : W) (l : Code) (reason : Nat) : W :=
  { w with values := w.values.setIfInBounds (l/2) (l%2+1), why := w.why.setIfInBounds (l/2) reason,
           trail := l::w.trail, todo := l::w.todo }

def keep (w : W) (l i : Nat) : W :=
  { w with buckets := w.buckets.setIfInBounds l (i::(w.buckets[l]?).getD []) }

def putBack (w : W) (l : Nat) (rest : List Nat) : W :=
  { w with buckets := w.buckets.setIfInBounds l (rest++(w.buckets[l]?).getD []) }

def visitBucket (stale : Code) : List Nat → W → W × Option Nat
  | [], w => (w,none)
  | i::rest, w =>
    match (w.rows[i]?).getD [] with
    | a::b::tail =>
      if a≠stale ∧ b≠stale then visitBucket stale rest w
      else
        let other := if a=stale then b else a
        if status w other=2 then visitBucket stale rest (keep w stale i)
        else
          match tail.find? (fun l => status w l != 1) with
          | some r =>
            let row := other::r::stale::(tail.erase r)
            let w' := keep {w with rows := w.rows.setIfInBounds i row} r i
            visitBucket stale rest w'
          | none =>
            let w' := keep w stale i
            if status w other=1 then (putBack w' stale rest,some i)
            else visitBucket stale rest (assign w' other (i+1))
    | _ => visitBucket stale rest w

def propagate : Nat → W → W × Option Nat
  | 0, w => (w,none)
  | k+1, w =>
    match w.todo with
    | [] => (w,none)
    | yes::rest =>
      let stale := negateCode yes
      let bucket := (w.buckets[stale]?).getD []
      let w' := {w with todo := rest, buckets := w.buckets.setIfInBounds stale []}
      let (s,err) := visitBucket stale bucket w'
      match err with
      | some i => (s,some i)
      | none => propagate k s

def install (fuel : Nat) (w : W) (c : Clause) : W :=
  let ls := c.map literalCode
  let avail := ls.filter (fun l => status w l != 1)
  let row := avail ++ ls.filter (fun l => status w l == 1)
  let i := w.rows.size
  let s := {w with rows := w.rows.push row}
  let s := match row with
    | a::b::_ => keep (keep s a i) b i
    | _ => s
  if w.contradiction.isSome then s
  else
    match avail with
    | [] => {s with contradiction := some i}
    | _ =>
      let s := match avail with
        | [a] => if status s a=0 then assign s a (i+1) else s
        | _ => s
      let (s,fail) := propagate fuel s
      {s with contradiction := fail}

def markVars (ls : List Code) (excludedVar : Option Nat) (bits : Nat) : Nat :=
  ls.foldl (fun b l => if some (l/2)=excludedVar then b else b ||| 2^(l/2)) bits

def reasons (w : W) (fail : Nat) (excludedVar : Option Nat) : List Nat := Id.run do
  let mut used := markVars ((w.rows[fail]?).getD []) excludedVar 0
  let mut out := [fail]
  for yes in w.trail do
    let v := yes/2
    if used.testBit v then
      let rid := (w.why[v]?).getD 0
      if rid>0 then
        let i := rid-1
        out := i::out
        used := markVars ((w.rows[i]?).getD []) (some v) used
  return out

/-- Return the reason for a failed assumption, if an assignment already
contradicts the negation of the target. A tautology may return no proposal. -/
def assumeNeg : List Lit → W → W × Option (Nat × Nat)
  | [], w => (w,none)
  | l::ls, w =>
    let c := literalCode l
    if status w c=2 then
      let i := (w.why[c/2]?).getD 0
      (w, if i=0 then none else some (i-1,c/2))
    else if status w c=0 then assumeNeg ls (assign w (negateCode c) 0)
    else assumeNeg ls w

def rollback (base changed : W) : W :=
  {changed with values := base.values, why := base.why, trail := base.trail,
                todo := base.todo, contradiction := base.contradiction}

def trial (fuel : Nat) (base : W) (c : Clause) : W × List Nat :=
  match base.contradiction with
  | some fail => (base,reasons base fail none)
  | none =>
    let (s,bad) := assumeNeg c base
    match bad with
    | some (i,v) => (base,reasons s i (some v))
    | none =>
      let (s,fail) := propagate fuel s
      (rollback base s, match fail with | none => [] | some i => reasons s i none)

def prefixState (db : Nat → Clause) (m numVars : Nat) : W :=
  (List.range m).foldl (fun s i => install (numVars+2) s (db i)) (initial numVars)

def verifyFrom (db : Nat → Clause) (numVars : Nat) : Nat → Nat → W → Bool
  | 0, _, _ => false
  | left+1, i, w =>
    let c := db i
    let (s,hints) := trial (numVars+2) w c
    go db i hints (start c) &&
      (if c=[] then true else verifyFrom db numVars left (i+1) (install (numVars+2) s c))

theorem replayed {db : Nat → Clause} {i : Nat} {hints : List Nat}
    (ok : go db i hints (start (db i))=true) (v : Nat → Bool)
    (inputs : ∀ j < i, (db j).eval v=true) : (db i).eval v=true := by
  by_contra fail
  apply go_sound _ _ v inputs _ _ _ ok
  apply denied_start
  intro l hl eq
  exact fail (List.any_eq_true.mpr ⟨l,hl,by simpa using eq⟩)

theorem verifyFrom_sound (db : Nat → Clause) (numVars left i : Nat) (w : W)
    (ok : verifyFrom db numVars left i w=true) (v : Nat → Bool)
    (inputs : ∀ j < i, (db j).eval v=true) : False := by
  induction left generalizing i w with
  | zero => simp [verifyFrom] at ok
  | succ k ih =>
    rcases he : trial (numVars+2) w (db i) with ⟨s,hints⟩
    simp only [verifyFrom,he] at ok
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp ok
    have sat := replayed step v inputs
    split at rest
    next empty => simp [empty,CNF.Clause.eval] at sat
    next nonempty =>
      apply ih _ _ rest
      intro j hj
      by_cases same : j=i
      · simpa [same] using sat
      · exact inputs j (by omega)

def verifiedStep (db : Nat → Clause) (i numVars : Nat) : Bool :=
  let (_, hints) := trial (numVars+2) (prefixState db i numVars) (db i)
  go db i hints (start (db i))

end Packing33Pilot.Rup.Watched


/-! Bounded, pure decoding for the p00 capsule. The reader requires exact
section lengths, consumes every byte, and returns none on an invalid field. -/
namespace Packing33Pilot.P00.Capsule
open Rup

structure Reader where
  data : Array Nat
  pos : Nat
  stop : Nat

def getByte (r : Reader) : Option (Nat × Reader) := do
  guard (r.pos < r.stop)
  let b ← r.data[r.pos]?
  guard (b < 256)
  return (b,{r with pos := r.pos+1})

def readVar : Nat → Reader → Option (Nat × Reader)
  | 0, _ => none
  | k+1, r => do
    let (b,r) ← getByte r
    if b<128 then return (b,r)
    let (hi,r) ← readVar k r
    return (b%128+128*hi,r)

def uint := readVar 8

def window (r : Reader) (n : Nat) : Option (Reader × Reader) := do
  guard (r.pos+n ≤ r.stop)
  return ({r with stop := r.pos+n},{r with pos := r.pos+n})

def digit (c : Char) : Option Nat :=
  let n := c.toNat
  if 65≤n ∧ n≤90 then some (n-65)
  else if 97≤n ∧ n≤122 then some (n-97+26)
  else if 48≤n ∧ n≤57 then some (n-48+52)
  else if n=43 then some 62
  else if n=47 then some 63 else none

def base64Part : List Char → Option (List Nat)
  | [] => some []
  | a::b::c::d::tail => do
    let p ← digit a
    let q ← digit b
    let b0 := 4*p+q/16
    if c='=' then
      guard (d='=' ∧ tail=[] ∧ q%16=0)
      return [b0]
    let t ← digit c
    let b1 := 16*(q%16)+t/4
    if d='=' then
      guard (tail=[] ∧ t%4=0)
      return [b0,b1]
    let u ← digit d
    let rest ← base64Part tail
    return b0::b1::(64*(t%4)+u)::rest
  | _ => none

def fromBase64 (parts : Array String) : Option (Array Nat) := do
  let mut out := #[]
  for part in parts do
    let ls ← base64Part part.toList
    out := ls.foldl (fun a n => a.push n) out
  return out

structure Tag where
  kind : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Inhabited

def tagArg (r : Reader) (prev : Array Nat) (k : Nat) : Option (Nat × Reader × Array Nat) := do
  let (z,r) ← uint r
  let old ← prev[k]?
  let delta := z/2
  guard (z%2=0 ∨ delta+1≤old)
  let value := if z%2=0 then old+delta else old-(delta+1)
  return (value,r,prev.setIfInBounds k value)

def tagLoop : Nat → Reader → Array Nat → Array Tag → Option (Array Tag × Reader)
  | 0, r, _, out => some (out,r)
  | n+1, r, prev, out => do
    let (k,r) ← getByte r
    guard (k≤8)
    let (a,r,prev) ← tagArg r prev (2*k)
    if k=1 ∨ k=2 then
      let (b,r,prev) ← tagArg r prev (2*k+1)
      tagLoop n r prev (out.push ⟨k,a,b⟩)
    else tagLoop n r prev (out.push ⟨k,a,0⟩)

def readGaps : Nat → Reader → Nat → Array Nat → Option (Array Nat × Reader)
  | 0, r, _, out => some (out,r)
  | n+1, r, previous, out => do
    let (d,r) ← uint r
    let next := previous+d
    readGaps n r next (out.push next)

structure Cut where
  target : List CellId
  nodes : Array (CellId × Nat)
  fuel : Nat

def cutLoopRows (points : Array CellId) :
    Nat → Reader → Nat → Array (CellId × Nat) → Option (Array (CellId × Nat) × Nat × Reader)
  | 0, r, first, rows => some (rows,first,r)
  | n+1, r, first, rows => do
    let (word,r) ← uint r
    let point ← points[word%64]?
    cutLoopRows points n r (first+word/64) (rows.push (point,first))

def cutLoop : Nat → Reader → Array Cut → Option (Array Cut × Reader)
  | 0, r, out => some (out,r)
  | n+1, r, out => do
    let (size,r) ← uint r
    guard (0<size ∧ size≤64)
    let (ids,r) ← readGaps size r 0 #[]
    guard (ids.all (fun i => decide (i<1089)))
    let points := ids.map cellOfCode
    let (count,r) ← uint r
    let (fuel,r) ← uint r
    guard (0<count ∧ count≤r.stop-r.pos ∧ 0<fuel ∧ fuel≤count)
    let (rows,first,r) ← cutLoopRows points count r 1 #[]
    guard (first=count)
    cutLoop n r (out.push ⟨points.toList,rows,fuel⟩)

def learnLoop : Nat → Reader → Array Clause → Option (Array Clause × Reader)
  | 0, r, out => some (out,r)
  | n+1, r, out => do
    let (size,r) ← uint r
    guard (size≤r.stop-r.pos)
    let (codes,r) ← readGaps size r 0 #[]
    guard (codes.all (fun k => decide (2≤k ∧ k<17036)))
    let lits := codes.toList.map (fun k => (k/2,k%2==1))
    learnLoop n r (out.push lits)

structure Packet where
  tags : Array Tag
  cuts : Array Cut
  learned : Array Clause

def decode (raw : Array Nat) : Option Packet := do
  let (nt,r) ← uint ⟨raw,0,raw.size⟩
  let (a,r) ← window r nt
  let (count,a) ← uint a
  guard (count≤a.stop-a.pos)
  let (tags,a) ← tagLoop count a (Array.replicate 18 0) #[]
  guard (a.pos=a.stop)
  let (nk,r) ← uint r
  let (b,r) ← window r nk
  let (count,b) ← uint b
  guard (count≤b.stop-b.pos)
  let (cuts,b) ← cutLoop count b #[]
  guard (b.pos=b.stop)
  let (count,r) ← uint r
  guard (count≤r.stop-r.pos)
  let (learned,r) ← learnLoop count r #[]
  guard (r.pos=r.stop)
  return ⟨tags,cuts,learned⟩

def metrics (parts : Array String) : Option (Nat × Nat × Nat × Nat) := do
  let bytes ← fromBase64 parts
  let p ← decode bytes
  return (p.tags.size,p.cuts.size,p.learned.size,p.cuts.foldl (fun total k => total+k.nodes.size) 0)

end Packing33Pilot.P00.Capsule


/-! Physical meaning of the regional counters and fixed hole units in p00. -/
namespace Packing33Pilot.P00
open Std.Sat

def baseOffset (q : Fin 4) : Nat :=
  if q.val = 0 then 0 else if q.val = 1 then 512 else if q.val = 2 then 1792 else 3072

def regionalHole (q : Fin 4) (i : Nat) : Nat := 3845 + pointCode (regionPoint q i)
def regionalRow (q : Fin 4) (i : Nat) : Nat := 4934 + baseOffset q + i * cap q

theorem cap_pos (q : Fin 4) : 0 < cap q := by
  unfold cap
  split <;> omega

theorem slot_decode (s : Slot) : slotOfCode (slotCode s) = s := by
  rcases s with ⟨r,c,a,b⟩
  simp only [slotOfCode,slotCode,Prod.mk.injEq,Fin.ext_iff]
  omega

theorem dimacs_place (x : Slot → Bool) (s : Slot) :
    dimacsValue x (varCode (.place s)) = x s := by
  have bound := slotCode_lt s
  have ub : slotCode s + 1 ≤ 3844 := by omega
  simp [varCode,dimacsValue,ub,slot_decode]

theorem dimacs_hole (x : Slot → Bool) (p : CellId) :
    dimacsValue x (varCode (.hole p)) = decide (pointOf p ∈ selectedHoles x) := by
  have low : ¬ 3845 + p.val ≤ 3844 := by omega
  have high : 3845 + p.val ≤ 4933 := by omega
  have decode : cellOfCode p.val = p := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt p.isLt
  simp [varCode,dimacsValue,low,high,decode]

theorem regional_point_inside (q : Fin 4) (i : Nat) (hi : i < 256) :
    regionPoint q i ∈ board 33 := by
  rw [mem_board]
  unfold regionPoint
  split_ifs <;> dsimp <;> omega

theorem point_decode {p : Cell} (hp : p ∈ board 33) :
    pointOf (cellOfCode (pointCode p)) = p := by
  rcases p with ⟨r,c⟩
  have inside := mem_board.mp hp
  simp only [pointOf,cellOfCode,pointCode,Prod.mk.injEq]
  dsimp at inside ⊢
  omega

theorem regional_hole_value (x : Slot → Bool) (q : Fin 4) (i : Nat) (hi : i < 256) :
    dimacsValue x (regionalHole q i) = decide (regionPoint q i ∈ selectedHoles x) := by
  have inside := regional_point_inside q i hi
  have hcode : pointCode (regionPoint q i) < 1089 := by
    have h := mem_board.mp inside
    unfold pointCode
    omega
  let p : CellId := ⟨pointCode (regionPoint q i),hcode⟩
  have decoder : cellOfCode (pointCode (regionPoint q i)) = p := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt hcode
  have hp : pointOf p = regionPoint q i := by
    rw [←decoder]
    exact point_decode inside
  simpa only [varCode,regionalHole,hp] using dimacs_hole x p

theorem regional_counter_value (x : Slot → Bool) (q : Fin 4) (i j : Nat)
    (hi : i < 256) (hj : j < cap q) :
    dimacsValue x (regionalRow q i + j) =
      decide (j < prefixCount (regionHoles x q) (i+1)) := by
  fin_cases q <;>
    dsimp [regionalRow,baseOffset,cap] at hj ⊢ <;>
    simp only [dimacsValue] <;>
    split_ifs <;> try omega
  all_goals
    dsimp [localCounter,cap]
    congr 3 <;> omega

theorem previous_row (q : Fin 4) (i j : Nat) (hi : 0 < i) :
    regionalRow q i - cap q + j = regionalRow q (i-1) + j := by
  fin_cases q <;> dsimp [regionalRow,baseOffset,cap] <;> omega

theorem previous_last (q : Fin 4) (i : Nat) (hi : 0 < i) :
    regionalRow q i - 1 = regionalRow q (i-1) + (cap q-1) := by
  fin_cases q <;> dsimp [regionalRow,baseOffset,cap] <;> omega

theorem regional_seed (x : Slot → Bool) (q : Fin 4) (i : Nat) (hi : i < 256) :
    CNF.Clause.eval (dimacsValue x) ([(regionalHole q i,false),(regionalRow q i,true)] : Rup.Clause) = true := by
  have row := regional_counter_value x q i 0 hi (cap_pos q)
  have hole := regional_hole_value x q i hi
  by_cases h : regionPoint q i ∈ selectedHoles x
  · have member : i ∈ regionHoles x q := by simp [regionHoles,hi,h]
    have next := counter_seed (regionHoles x q) i member
    simpa [CNF.Clause.eval,hole,Nat.add_zero,h] using row.trans (by simp [next])
  · simp [CNF.Clause.eval,hole,h]

theorem regional_carry (x : Slot → Bool) (q : Fin 4) (i j : Nat)
    (hi : 0 < i) (hi' : i < 256) (hj : j < cap q) :
    CNF.Clause.eval (dimacsValue x) ([(regionalRow q i-cap q+j,false),(regionalRow q i+j,true)] : Rup.Clause) = true := by
  have hp : i-1 < 256 := by omega
  have ip : i-1+1 = i := by omega
  have prev := regional_counter_value x q (i-1) j hp hj
  have next := regional_counter_value x q i j hi' hj
  rw [ip] at prev
  rw [previous_row q i j hi]
  by_cases h : j < prefixCount (regionHoles x q) i
  · have step := counter_carry (regionHoles x q) i j h
    simp [CNF.Clause.eval,prev,next,h,step]
  · simp [CNF.Clause.eval,prev,h]

theorem regional_step (x : Slot → Bool) (q : Fin 4) (i j : Nat)
    (hi : 0 < i) (hi' : i < 256) (hj : j+1 < cap q) :
    CNF.Clause.eval (dimacsValue x) ([(regionalHole q i,false),(regionalRow q i-cap q+j,false),
        (regionalRow q i+j+1,true)] : Rup.Clause) = true := by
  have hp : i-1 < 256 := by omega
  have ip : i-1+1 = i := by omega
  have prev := regional_counter_value x q (i-1) j hp (by omega)
  have next := regional_counter_value x q i (j+1) hi' hj
  have hole := regional_hole_value x q i hi'
  rw [ip] at prev
  rw [previous_row q i j hi]
  by_cases h : regionPoint q i ∈ selectedHoles x
  · have member : i ∈ regionHoles x q := by simp [regionHoles,hi',h]
    by_cases old : j < prefixCount (regionHoles x q) i
    · have step := counter_step (regionHoles x q) i j member old
      simp [CNF.Clause.eval,Nat.add_assoc,prev,next,hole,h,old,step]
    · simp [CNF.Clause.eval,prev,hole,h,old]
  · simp [CNF.Clause.eval,hole,h]

theorem regional_overflow (x : Slot → Bool) (sig : Signature x) (q : Fin 4) (i : Nat)
    (hi : 0 < i) (hi' : i < 256) :
    CNF.Clause.eval (dimacsValue x) ([(regionalHole q i,false),(regionalRow q i-1,false)] : Rup.Clause) = true := by
  have capPositive := cap_pos q
  have hp : i-1 < 256 := by omega
  have ip : i-1+1 = i := by omega
  have prev := regional_counter_value x q (i-1) (cap q-1) hp (by omega)
  have hole := regional_hole_value x q i hi'
  rw [ip] at prev
  rw [previous_last q i hi]
  by_cases h : regionPoint q i ∈ selectedHoles x
  · have member : i ∈ regionHoles x q := by simp [regionHoles,hi',h]
    have bound := le_trans (prefix_le_total (regionHoles x q) (i+1)) (sig.1 q)
    have growth := prefix_succ (regionHoles x q) i
    rw [if_pos member] at growth
    have no : ¬ cap q-1 < prefixCount (regionHoles x q) i := by omega
    simp [CNF.Clause.eval,hole,prev,h,no]
  · simp [CNF.Clause.eval,hole,h]

theorem cross_unit (x : Slot → Bool) (sig : Signature x) (p : CellId)
    (axis : (pointOf p).1=16 ∨ (pointOf p).2=16) :
    CNF.Clause.eval (dimacsValue x) ([(3845+p.val,false)] : Rup.Clause) = true := by
  have no : pointOf p ∉ selectedHoles x := by
    intro h
    have hh := sig.2.1 (pointOf p) h
    rcases axis with r | c
    · exact hh.1 r
    · exact hh.2 c
  have value : dimacsValue x (3845+p.val) = false := by
    simpa [varCode,no] using dimacs_hole x p
  simp [CNF.Clause.eval,value]

theorem fixed_unit (x : Slot → Bool) (sig : Signature x) (p : CellId)
    (corner : ((pointOf p).1 < 16 ∧ (pointOf p).2 < 16) ∨
      (16 < (pointOf p).1 ∧ 16 < (pointOf p).2)) :
    CNF.Clause.eval (dimacsValue x) ([(3845+p.val, decide (pointOf p=(2,3) ∨ pointOf p=(3,0) ∨
      pointOf p=(30,29) ∨ pointOf p=(29,32)))] : Rup.Clause) = true := by
  have iffHole := sig.2.2 (pointOf p) corner
  have value := dimacs_hole x p
  simp only [varCode,iffHole] at value
  simp [CNF.Clause.eval,value]

end Packing33Pilot.P00


/-!
A finite three-column transfer for open V-pentomino strips. Rows outside
the required core remain in all collision tests and in the emitted interface.
-/
namespace CapDP.GeometryTransfer

abbrev Rows := Finset Nat

structure Group where
  first : Rows
  middle : Rows
  last : Rows
  deriving DecidableEq

structure Boundary where
  now : Rows
  next : Rows
  deriving DecidableEq

def emptyGroup : Group := ⟨∅, ∅, ∅⟩

def combine (a b : Group) : Group :=
  ⟨a.first ∪ b.first, a.middle ∪ b.middle, a.last ∪ b.last⟩

def Compatible (a b : Group) : Prop :=
  Disjoint a.first b.first ∧ Disjoint a.middle b.middle ∧ Disjoint a.last b.last

instance (a b : Group) : Decidable (Compatible a b) := by
  unfold Compatible
  infer_instance

/-- Full column footprints of one V with upper-left bounding-box row `r`.
The two Boolean flags choose the bottom horizontal arm and right vertical arm. -/
def tile (r : Nat) (bottom right : Bool) : Group :=
  let h : Rows := {r + if bottom then 2 else 0}
  let v : Rows := {r, r+1, r+2}
  if right then ⟨h,h,v⟩ else ⟨v,h,h⟩

def lane (g : Group) (c : Nat) : Rows :=
  if c = 0 then g.first else if c = 1 then g.middle else if c = 2 then g.last else ∅

theorem mem_tile_lane (r : Nat) (bottom right : Bool) (c y : Nat) (hc : c < 3) :
    y ∈ lane (tile r bottom right) c ↔
    r ≤ y ∧ y < r+3 ∧
      (y = r + (if bottom then 2 else 0) ∨ c = (if right then 2 else 0)) := by
  interval_cases c <;> cases bottom <;> cases right <;> simp [lane, tile] <;> omega

theorem hits_core_iff_anchor (height r : Nat) (bottom right : Bool) :
    (∃ c < 3, ∃ y < height, y ∈ lane (tile r bottom right) c) ↔ r < height := by
  constructor
  · rintro ⟨c, hc, y, hy, h⟩
    exact lt_of_le_of_lt ((mem_tile_lane r bottom right c y hc).mp h).1 hy
  · intro hr
    let c : Nat := if right then 2 else 0
    have hc : c < 3 := by cases right <;> simp [c]
    refine ⟨c, hc, r, hr, (mem_tile_lane r bottom right c r hc).mpr ?_⟩
    exact ⟨le_rfl, by omega, Or.inr rfl⟩

def tilesAt (height : Nat) : List Group :=
  (List.range height).flatMap fun r =>
    [tile r false false, tile r false true, tile r true false, tile r true true]

theorem mem_tilesAt (height r : Nat) (bottom right : Bool) (hr : r < height) :
    tile r bottom right ∈ tilesAt height := by
  apply List.mem_flatMap.mpr
  refine ⟨r, List.mem_range.mpr hr, ?_⟩
  cases bottom <;> cases right <;> simp

theorem mem_tilesAt_iff (height : Nat) (g : Group) :
    g ∈ tilesAt height ↔ ∃ r < height, ∃ b q : Bool, g = tile r b q := by
  constructor
  · intro h
    obtain ⟨r, hr, hg⟩ := List.mem_flatMap.mp h
    have choices : g = tile r false false ∨ g = tile r false true ∨
        g = tile r true false ∨ g = tile r true true := by simpa using hg
    rcases choices with hf | hf | hf | hf
    · exact ⟨r, List.mem_range.mp hr, false, false, hf⟩
    · exact ⟨r, List.mem_range.mp hr, false, true, hf⟩
    · exact ⟨r, List.mem_range.mp hr, true, false, hf⟩
    · exact ⟨r, List.mem_range.mp hr, true, true, hf⟩
  · rintro ⟨r, hr, b, q, rfl⟩
    exact mem_tilesAt height r b q hr

/-- A width-three bounding box must fit to the right. In the final two
columns the empty list allows only the group with empty footprint. -/
def columnTiles (width height col : Nat) : List Group :=
  if col+3 ≤ width then tilesAt height else []

theorem legal_tile_in_column (height width row col : Nat) (b r : Bool)
    (hr : row < height) (hc : col+3 ≤ width) :
    tile row b r ∈ columnTiles width height col := by
  simpa [columnTiles, hc] using mem_tilesAt height row b r hr

def footprint : List Group → Group
  | [] => emptyGroup
  | t :: ts => combine t (footprint ts)

/-- An actual selected sublist of distinct positions in the column's tile
enumeration, with all selected footprints mutually disjoint. -/
inductive Selection : List Group → List Group → Prop
  | nil : Selection [] []
  | skip (t : Group) {ts ss : List Group} (rest : Selection ts ss) :
      Selection (t::ts) ss
  | take (t : Group) {ts ss : List Group} (rest : Selection ts ss)
      (clear : Compatible t (footprint ss)) :
      Selection (t::ts) (t::ss)

def groups : List Group → Finset Group
  | [] => {emptyGroup}
  | t :: ts =>
    let older := groups ts
    older ∪ (older.filter (Compatible t)).image (combine t)

theorem selected_mem {pool chosen : List Group} (h : Selection pool chosen) :
    footprint chosen ∈ groups pool := by
  induction h with
  | nil => simp [footprint, groups]
  | skip t rest ih =>
    exact Finset.mem_union_left _ ih
  | take t rest clear ih =>
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_, Finset.mem_filter.mpr ⟨ih, clear⟩, rfl⟩)

theorem mem_groups_iff {pool : List Group} {g : Group} :
    g ∈ groups pool ↔ ∃ chosen, Selection pool chosen ∧ footprint chosen = g := by
  constructor
  · induction pool generalizing g with
    | nil =>
      intro h
      have h' : g = emptyGroup := by simpa [groups] using h
      exact ⟨[], Selection.nil, h'.symm⟩
    | cons t ts ih =>
      intro h
      rw [groups] at h
      rcases Finset.mem_union.mp h with keep | add
      · obtain ⟨ss, hs, eq⟩ := ih (g := _) keep
        exact ⟨ss, Selection.skip t hs, eq⟩
      · obtain ⟨g', hg', eq⟩ := Finset.mem_image.mp add
        obtain ⟨hg, clear⟩ := Finset.mem_filter.mp hg'
        obtain ⟨ss, hs, rfl⟩ := ih (g := _) hg
        exact ⟨t::ss, Selection.take t hs clear, eq⟩
  · rintro ⟨ss, hs, rfl⟩
    exact selected_mem hs

/-- Nonoverlap of an explicitly filtered physical selection is sufficient
to place its footprint among the computed column choices. -/
def Nonoverlap : List Group → Prop
  | [] => True
  | t :: ts => Compatible t (footprint ts) ∧ Nonoverlap ts

theorem filter_selection (pool : List Group) (keep : Group → Bool)
    (ok : Nonoverlap (pool.filter keep)) : Selection pool (pool.filter keep) := by
  induction pool with
  | nil => exact Selection.nil
  | cons t ts ih =>
    by_cases h : keep t = true
    · have h' : Compatible t (footprint (ts.filter keep)) ∧ Nonoverlap (ts.filter keep) := by
        simpa [h, Nonoverlap] using ok
      simpa [h] using Selection.take t (ih h'.2) h'.1
    · have h' : Nonoverlap (ts.filter keep) := by simpa [h] using ok
      simpa [h] using Selection.skip t (ih h')

structure Column where
  pool : List Group
  required : Rows

/-- The aggregate occupation at the next unprocessed column is contributed
by groups centered at its two preceding anchors. -/
def pending (twoBack oneBack : Group) : Boundary :=
  ⟨twoBack.last ∪ oneBack.middle, oneBack.last⟩

def advance (s : Boundary) (g : Group) : Boundary := ⟨s.next ∪ g.middle, g.last⟩

theorem advance_pending (a b g : Group) :
    advance (pending a b) g = pending b g := rfl

def Fits (core target : Rows) (s : Boundary) (g : Group) : Prop :=
  Disjoint s.now g.first ∧ Disjoint s.next g.middle ∧ (s.now ∪ g.first) ∩ core = target

instance (core target : Rows) (s : Boundary) (g : Group) : Decidable (Fits core target s g) := by
  unfold Fits
  infer_instance

def emitted (core : Rows) (s : Boundary) (g : Group) : Rows := (s.now ∪ g.first) \ core

/-- All three possible cross-anchor collisions, plus the exact coverage of
the current core column. Each disjointness test includes overhang rows. -/
def PhysicalFit (core target : Rows) (a b g : Group) : Prop :=
  Disjoint a.last g.first ∧ Disjoint b.middle g.first ∧ Disjoint b.last g.middle ∧
    (a.last ∪ b.middle ∪ g.first) ∩ core = target

private theorem disjoint_merge (x y z : Rows) :
    Disjoint (x ∪ y) z ↔ Disjoint x z ∧ Disjoint y z := by
  constructor
  · intro h
    constructor
    · apply Finset.disjoint_left.mpr
      intro a ha hz
      exact Finset.disjoint_left.mp h (Finset.mem_union_left _ ha) hz
    · apply Finset.disjoint_left.mpr
      intro a ha hz
      exact Finset.disjoint_left.mp h (Finset.mem_union_right _ ha) hz
  · rintro ⟨hx,hy⟩
    apply Finset.disjoint_left.mpr
    intro a ha hz
    rcases Finset.mem_union.mp ha with h | h
    · exact Finset.disjoint_left.mp hx h hz
    · exact Finset.disjoint_left.mp hy h hz

theorem fits_pending (core target : Rows) (a b g : Group) :
    Fits core target (pending a b) g ↔ PhysicalFit core target a b g := by
  simp only [Fits, PhysicalFit, pending, disjoint_merge, and_assoc]

/-- All terminal boundaries and ordered overhang columns, obtained by
successive transfers. Finsets merge coincident complete outputs. -/
def evaluate (core : Rows) : List Column → Boundary → Finset (Boundary × List Rows)
  | [], s => {(s, [])}
  | c :: cs, s =>
    ((groups c.pool).filter (Fits core c.required s)).biUnion fun g =>
      (evaluate core cs (advance s g)).image fun p => (p.1, emitted core s g :: p.2)

/-- A physical strip schedule chooses actual disjoint tiles in each anchor
column. Its independent compatibility test uses the full footprints of
the last two tile groups, before eliminating the current column. -/
inductive Schedule (core : Rows) : Group → Group → List Column → Boundary → List Rows → Prop
  | done (a b : Group) : Schedule core a b [] (pending a b) []
  | step {a b : Group} {c : Column} {cs : List Column} {chosen : List Group}
      {endState : Boundary} {output : List Rows}
      (pick : Selection c.pool chosen)
      (fit : PhysicalFit core c.required a b (footprint chosen))
      (rest : Schedule core b (footprint chosen) cs endState output) :
      Schedule core a b (c::cs) endState
        (emitted core (pending a b) (footprint chosen) :: output)

theorem schedule_mem {core : Rows} {a b : Group} {cs : List Column}
    {endState : Boundary} {output : List Rows}
    (h : Schedule core a b cs endState output) :
    (endState,output) ∈ evaluate core cs (pending a b) := by
  induction h with
  | done a b => simp [evaluate]
  | step pick fit rest ih =>
    rw [evaluate]
    apply Finset.mem_biUnion.mpr
    exact ⟨_, Finset.mem_filter.mpr ⟨selected_mem pick, (fits_pending ..).mpr fit⟩,
      Finset.mem_image.mpr ⟨_, ih, rfl⟩⟩

theorem evaluate_iff_schedule (core : Rows) (a b : Group) (cs : List Column)
    (endState : Boundary) (output : List Rows) :
    (endState,output) ∈ evaluate core cs (pending a b) ↔ Schedule core a b cs endState output := by
  constructor
  · induction cs generalizing a b endState output with
    | nil =>
      intro h
      rw [evaluate] at h
      have eq : (endState, output) = (pending a b, []) := Finset.mem_singleton.mp h
      have he : endState = pending a b := congrArg Prod.fst eq
      have ho : output = [] := congrArg Prod.snd eq
      subst endState
      subst output
      exact Schedule.done a b
    | cons c cs ih =>
      intro h
      rw [evaluate] at h
      obtain ⟨g, hg, hp⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hg
      obtain ⟨chosen, hchosen, rfl⟩ := mem_groups_iff.mp hm
      obtain ⟨⟨last, trace⟩, htrace, heq⟩ := Finset.mem_image.mp hp
      cases heq
      exact Schedule.step hchosen ((fits_pending ..).mp hf) (ih _ _ _ _ htrace)
  · exact schedule_mem

end CapDP.GeometryTransfer


/-! Minimum-cost pruning and the exact two-column join for the 17×33 lower rectangle. -/
namespace CapDP.LowerTransfer

abbrev Layer (σ : Type) := Finset (σ × Nat)

/-- Every attained state and cost in `raw` has an equal state at no larger
attained cost in `kept`. -/
def Covers {σ : Type} (kept raw : Layer σ) : Prop :=
  ∀ p ∈ raw, ∃ q ∈ kept, q.1 = p.1 ∧ q.2 ≤ p.2

def minima {σ : Type} [DecidableEq σ] (f : Layer σ) : Layer σ :=
  f.filter fun p => (f.filter fun q => q.1 = p.1 ∧ q.2 < p.2) = ∅

theorem minima_subset {σ : Type} [DecidableEq σ] (f : Layer σ) : minima f ⊆ f := by
  intro p hp
  exact (Finset.mem_filter.mp hp).1

theorem minima_cover {σ : Type} [DecidableEq σ] (f : Layer σ) : Covers (minima f) f := by
  rintro ⟨s,c⟩ hc
  classical
  let P : Nat → Prop := fun n => (s,n) ∈ f
  have ex : ∃ n, P n := ⟨c,hc⟩
  let n := Nat.find ex
  have hn : (s,n) ∈ f := Nat.find_spec ex
  have least (k : Nat) (hk : (s,k) ∈ f) : n ≤ k := Nat.find_min' ex hk
  refine ⟨(s,n), Finset.mem_filter.mpr ⟨hn, ?_⟩, rfl, least c hc⟩
  ext q
  constructor
  · intro hq
    obtain ⟨hqf, eq, lt⟩ := Finset.mem_filter.mp hq
    rcases q with ⟨t,v⟩
    change t = s at eq
    change v < n at lt
    subst t
    exact False.elim ((Nat.not_lt_of_ge (least v hqf)) lt)
  · intro hq
    exact False.elim (by simp at hq)

theorem covers_trans {σ : Type} {a b c : Layer σ} (ab : Covers a b) (bc : Covers b c) :
    Covers a c := by
  intro p hp
  obtain ⟨q,hq,kq,vq⟩ := bc p hp
  obtain ⟨r,hr,kr,vr⟩ := ab q hq
  exact ⟨r,hr,kr.trans kq,vr.trans vq⟩

/-- A transition depends only on the current carry and fixed data for the
column. Its nonnegative cost is added to the holes already finalized. -/
def extend {σ : Type} [DecidableEq σ] (f : Layer σ) (edges : σ → Layer σ) : Layer σ :=
  f.biUnion fun p => (edges p.1).image fun e => (e.1,p.2+e.2)

theorem extend_covers {σ : Type} [DecidableEq σ] {f g : Layer σ} (h : Covers f g)
    (edges : σ → Layer σ) : Covers (extend f edges) (extend g edges) := by
  intro p hp
  obtain ⟨old, hold, hnext⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨edge, hedge, rfl⟩ := Finset.mem_image.mp hnext
  obtain ⟨q, hq, hkey, hcost⟩ := h old hold
  refine ⟨(edge.1,q.2+edge.2), ?_, rfl, Nat.add_le_add_right hcost _⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨q,hq,Finset.mem_image.mpr ⟨edge, ?_, rfl⟩⟩
  rw [hkey]
  exact hedge

theorem extend_subset {σ : Type} [DecidableEq σ] {f g : Layer σ} (sub : f ⊆ g)
    (edges : σ → Layer σ) : extend f edges ⊆ extend g edges := by
  intro p hp
  obtain ⟨old, ho, hnext⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨old, sub ho, hnext⟩

def run {σ : Type} [DecidableEq σ] (prune : Bool) :
    List (σ → Layer σ) → Layer σ → Layer σ
  | [], f => f
  | e :: es, f => run prune es (if prune then minima (extend f e) else extend f e)

theorem run_covers {σ : Type} [DecidableEq σ] (es : List (σ → Layer σ)) {f g : Layer σ}
    (h : Covers f g) : Covers (run true es f) (run false es g) := by
  induction es generalizing f g with
  | nil => exact h
  | cons e es ih =>
    exact ih (covers_trans (minima_cover _) (extend_covers h e))

theorem run_subset {σ : Type} [DecidableEq σ] (es : List (σ → Layer σ)) {f g : Layer σ}
    (sub : f ⊆ g) : run true es f ⊆ run false es g := by
  induction es generalizing f g with
  | nil => exact sub
  | cons e es ih =>
    apply ih
    intro p hp
    exact extend_subset sub e ((minima_subset _) hp)

/-- The budget cutoff also preserves every path ending within the budget,
since each future column charges a natural number of newly finalized holes. -/
theorem prior_cost_le_of_accepted {old extra budget : Nat} (h : old + extra ≤ budget) :
    old ≤ budget := by omega

abbrev Rows := Finset Nat

structure Seam where
  first : Rows
  second : Rows
  deriving DecidableEq

/-- The left state lists absolute columns (16,17). The right state lists
absolute columns (17,16). Both include the common fixed upper occupation. -/
def Joinable (base left right : Seam) : Prop :=
  left.first ∩ right.second = base.first ∧ left.second ∩ right.first = base.second

def ExtraFree (base left right : Seam) : Prop :=
  Disjoint (left.first \ base.first) (right.second \ base.first) ∧
  Disjoint (left.second \ base.second) (right.first \ base.second)

theorem overlap_iff_extra (base x y : Rows) (bx : base ⊆ x) (by' : base ⊆ y) :
    x ∩ y = base ↔ Disjoint (x \ base) (y \ base) := by
  constructor
  · intro eq
    apply Finset.disjoint_left.mpr
    intro p px py
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp px
    have hb : p ∈ x ∩ y := Finset.mem_inter.mpr ⟨hx,(Finset.mem_sdiff.mp py).1⟩
    rw [eq] at hb
    exact hn hb
  · intro h
    ext p
    constructor
    · intro hp
      by_contra outside
      obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hp
      exact Finset.disjoint_left.mp h (Finset.mem_sdiff.mpr ⟨hx,outside⟩)
        (Finset.mem_sdiff.mpr ⟨hy,outside⟩)
    · intro hp
      exact Finset.mem_inter.mpr ⟨bx hp,by' hp⟩

theorem joinable_iff_extra (base left right : Seam)
    (hl₁ : base.first ⊆ left.first) (hr₁ : base.first ⊆ right.second)
    (hl₂ : base.second ⊆ left.second) (hr₂ : base.second ⊆ right.first) :
    Joinable base left right ↔ ExtraFree base left right := by
  exact and_congr (overlap_iff_extra _ _ _ hl₁ hr₁) (overlap_iff_extra _ _ _ hl₂ hr₂)

def rowsAt (points : Finset (Nat × Nat)) (c : Nat) : Rows :=
  (points.filter (fun q => q.2 = c)).image Prod.fst

theorem mem_rowsAt (points : Finset (Nat × Nat)) (r c : Nat) :
    r ∈ rowsAt points c ↔ (r,c) ∈ points := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩, hp, hi⟩ := Finset.mem_image.mp h
    obtain ⟨hit,hj⟩ := Finset.mem_filter.mp hp
    change i = r at hi
    change j = c at hj
    simpa only [hi,hj] using hit
  · intro h
    exact Finset.mem_image.mpr ⟨(r,c),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

/-- Absolute-coordinate criterion for disjoint left/right residual
footprints. Bounds follow from the partition of width-three boxes by anchor. -/
theorem disjoint_iff_seam (left right : Finset (Nat × Nat))
    (hl : ∀ p ∈ left, p.2 ≤ 17) (hr : ∀ p ∈ right, 16 ≤ p.2) :
    Disjoint left right ↔
      Disjoint (rowsAt left 16) (rowsAt right 16) ∧
      Disjoint (rowsAt left 17) (rowsAt right 17) := by
  constructor
  · intro h
    have each (c : Nat) : Disjoint (rowsAt left c) (rowsAt right c) := by
      apply Finset.disjoint_left.mpr
      intro r l q
      exact Finset.disjoint_left.mp h ((mem_rowsAt ..).mp l) ((mem_rowsAt ..).mp q)
    exact ⟨each 16,each 17⟩
  · rintro ⟨a,b⟩
    apply Finset.disjoint_left.mpr
    rintro ⟨r,c⟩ l q
    have l' : c ≤ 17 := hl _ l
    have q' : 16 ≤ c := hr _ q
    have hc : c = 16 ∨ c = 17 := by omega
    rcases hc with rfl | rfl
    · exact Finset.disjoint_left.mp a ((mem_rowsAt ..).mpr l) ((mem_rowsAt ..).mpr q)
    · exact Finset.disjoint_left.mp b ((mem_rowsAt ..).mpr l) ((mem_rowsAt ..).mpr q)

def newHoles (core : Rows) (left right : Seam) : Nat :=
  (core \ (left.first ∪ right.second)).card + (core \ (left.second ∪ right.first)).card

def joinedCost (core : Rows) (left right : Seam) (lcost rcost : Nat) : Nat :=
  lcost + rcost + newHoles core left right

theorem exact_hole_count (core : Rows) (left right : Seam)
    (ha : left.first ∪ right.second ⊆ core) (hb : left.second ∪ right.first ⊆ core) :
    newHoles core left right + (left.first ∪ right.second).card +
      (left.second ∪ right.first).card = 2 * core.card := by
  have a := Finset.card_sdiff_add_card_eq_card ha
  have b := Finset.card_sdiff_add_card_eq_card hb
  unfold newHoles
  omega

theorem seam_34 (left right : Seam)
    (ha : left.first ∪ right.second ⊆ Finset.range 17)
    (hb : left.second ∪ right.first ⊆ Finset.range 17) :
    newHoles (Finset.range 17) left right =
      34 - (left.first ∪ right.second).card - (left.second ∪ right.first).card := by
  have h := exact_hole_count _ _ _ ha hb
  simp only [Finset.card_range] at h
  omega

def score (base state : Seam) (cost : Nat) : Int :=
  (state.first.card : Int) + state.second.card - base.first.card - base.second.card - cost

/-- On collision-free pairs the score threshold is equivalent to the
physical hole budget. The arithmetic is over integers, including negative scores. -/
theorem score_iff_budget (base left right : Seam) (core : Rows) (lcost rcost budget : Nat)
    (hjoin : Joinable base left right)
    (ha : left.first ∪ right.second ⊆ core) (hb : left.second ∪ right.first ⊆ core) :
    joinedCost core left right lcost rcost ≤ budget ↔
      2 * (core.card : Int) - base.first.card - base.second.card - budget ≤
        score base left lcost + score base right rcost := by
  have h₁ := Finset.card_union_add_card_inter left.first right.second
  have h₂ := Finset.card_union_add_card_inter left.second right.first
  rw [hjoin.1] at h₁
  rw [hjoin.2] at h₂
  have holes := exact_hole_count _ _ _ ha hb
  unfold joinedCost score
  omega

def Accepts (core : Rows) (base : Seam) (budget : Nat) (left right : Layer Seam) : Prop :=
  ∃ l ∈ left, ∃ r ∈ right, Joinable base l.1 r.1 ∧ joinedCost core l.1 r.1 l.2 r.2 ≤ budget

theorem accepts_of_covers {core : Rows} {base : Seam} {budget : Nat}
    {lRaw rRaw lKept rKept : Layer Seam}
    (hl : Covers lKept lRaw) (hr : Covers rKept rRaw)
    (h : Accepts core base budget lRaw rRaw) : Accepts core base budget lKept rKept := by
  obtain ⟨l,lm,r,rm,compat,cost⟩ := h
  obtain ⟨u,lu,ul,cu⟩ := hl l lm
  obtain ⟨v,rv,vr,cv⟩ := hr r rm
  refine ⟨u,lu,v,rv,?_,?_⟩
  · simpa only [ul,vr] using compat
  · rw [ul,vr]
    unfold joinedCost at cost ⊢
    omega

theorem accepts_minima_iff (core : Rows) (base : Seam) (budget : Nat) (left right : Layer Seam) :
    Accepts core base budget (minima left) (minima right) ↔ Accepts core base budget left right := by
  constructor
  · rintro ⟨l,hl,r,hr,hj,hc⟩
    exact ⟨l,minima_subset _ hl,r,minima_subset _ hr,hj,hc⟩
  · exact accepts_of_covers (minima_cover _) (minima_cover _)

theorem accepts_run_iff (core : Rows) (base : Seam) (budget : Nat) (left right : Layer Seam)
    (leftSteps rightSteps : List (Seam → Layer Seam)) :
    Accepts core base budget (run true leftSteps left) (run true rightSteps right) ↔
      Accepts core base budget (run false leftSteps left) (run false rightSteps right) := by
  constructor
  · rintro ⟨l,hl,r,hr,hj,hc⟩
    exact ⟨l, run_subset leftSteps (show left ⊆ left from fun ⦃_⦄ h => h) hl,
      r, run_subset rightSteps (show right ⊆ right from fun ⦃_⦄ h => h) hr, hj, hc⟩
  · apply accepts_of_covers
    · exact run_covers leftSteps (fun p h => ⟨p,h,rfl,le_rfl⟩)
    · exact run_covers rightSteps (fun p h => ⟨p,h,rfl,le_rfl⟩)

def within {σ : Type} (cap : Nat) (f : Layer σ) : Layer σ :=
  f.filter fun p => p.2 ≤ cap

theorem empty_capped_floor {σ : Type} {cap : Nat} {f : Layer σ} (h : within cap f = ∅) :
    ∀ p ∈ f, cap+1 ≤ p.2 := by
  intro p hp
  by_contra! low
  have mem : p ∈ within cap f := Finset.mem_filter.mpr ⟨hp, by omega⟩
  rw [h] at mem
  simp at mem

theorem independent_floors_exclude {core : Rows} {base : Seam} {budget a b : Nat}
    {left right : Layer Seam}
    (hl : ∀ p ∈ left, a ≤ p.2) (hr : ∀ p ∈ right, b ≤ p.2) (tooMany : budget < a+b) :
    ¬ Accepts core base budget left right := by
  rintro ⟨l,lm,r,rm,_,cost⟩
  have lfloor := hl l lm
  have rfloor := hr r rm
  unfold joinedCost at cost
  omega

theorem restrict_by_opposite_floors {core : Rows} {base : Seam} {budget a b : Nat}
    {left right : Layer Seam} (hl : ∀ p ∈ left, a ≤ p.2) (hr : ∀ p ∈ right, b ≤ p.2) :
    Accepts core base budget (within (budget-b) left) (within (budget-a) right) ↔
      Accepts core base budget left right := by
  constructor
  · rintro ⟨l,lm,r,rm,hj,hc⟩
    exact ⟨l,(Finset.mem_filter.mp lm).1,r,(Finset.mem_filter.mp rm).1,hj,hc⟩
  · rintro ⟨l,lm,r,rm,hj,hc⟩
    have lfloor := hl l lm
    have rfloor := hr r rm
    refine ⟨l,Finset.mem_filter.mpr ⟨lm, ?_⟩,r,Finset.mem_filter.mpr ⟨rm, ?_⟩,hj,hc⟩
    all_goals
      unfold joinedCost at hc
      omega

end CapDP.LowerTransfer


/-! Exact hole counts in the nine physical regions, before any symmetry choice. -/
namespace Packing33Pilot.Budget

theorem trichotomy_count {α : Type*} [DecidableEq α]
    (H : Finset α) (f : α → Nat) (k : Nat) :
    (H.filter (fun p => f p < k)).card + (H.filter (fun p => f p = k)).card +
      (H.filter (fun p => k < f p)).card = H.card := by
  let A := H.filter (fun p => f p < k)
  let B := H.filter (fun p => f p = k)
  let C := H.filter (fun p => k < f p)
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hq).2
    omega
  have abc : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h2 := (Finset.mem_filter.mp hq).2
    rcases Finset.mem_union.mp hp with hl | hm
    · have h1 := (Finset.mem_filter.mp hl).2
      omega
    · have h1 := (Finset.mem_filter.mp hm).2
      omega
  have all : A ∪ B ∪ C = H := by
    ext p
    simp only [A,B,C,Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro hp
      by_cases hlt : f p < k
      · exact Or.inl (Or.inl ⟨hp,hlt⟩)
      · by_cases heq : f p = k
        · exact Or.inl (Or.inr ⟨hp,heq⟩)
        · exact Or.inr ⟨hp,by omega⟩
  change A.card+B.card+C.card=H.card
  rw [←Finset.card_union_of_disjoint ab,←Finset.card_union_of_disjoint abc,all]

def ofHoles (H : Tile) : Counts :=
  let n := H.filter (fun p => p.1 < 16)
  let m := H.filter (fun p => p.1 = 16)
  let s := H.filter (fun p => 16 < p.1)
  ⟨(n.filter (fun p => p.2 < 16)).card,
   (n.filter (fun p => p.2 = 16)).card,
   (n.filter (fun p => 16 < p.2)).card,
   (m.filter (fun p => p.2 < 16)).card,
   (m.filter (fun p => p.2 = 16)).card,
   (m.filter (fun p => 16 < p.2)).card,
   (s.filter (fun p => p.2 < 16)).card,
   (s.filter (fun p => p.2 = 16)).card,
   (s.filter (fun p => 16 < p.2)).card⟩

theorem top_count (H : Tile) :
    (ofHoles H).nw+(ofHoles H).north+(ofHoles H).ne =
      (H.filter (fun p => p.1 < 16)).card := by
  simpa only [ofHoles] using
    trichotomy_count (H.filter (fun p => p.1 < 16)) (fun p => p.2) 16

theorem middle_row_count (H : Tile) :
    (ofHoles H).west+(ofHoles H).center+(ofHoles H).east =
      (H.filter (fun p => p.1 = 16)).card := by
  simpa only [ofHoles] using
    trichotomy_count (H.filter (fun p => p.1 = 16)) (fun p => p.2) 16

theorem bottom_count (H : Tile) :
    (ofHoles H).sw+(ofHoles H).south+(ofHoles H).se =
      (H.filter (fun p => 16 < p.1)).card := by
  simpa only [ofHoles] using
    trichotomy_count (H.filter (fun p => 16 < p.1)) (fun p => p.2) 16

theorem left_count (H : Tile) :
    (ofHoles H).nw+(ofHoles H).west+(ofHoles H).sw =
      (H.filter (fun p => p.2 < 16)).card := by
  simpa only [ofHoles,Finset.filter_filter,and_comm] using
    trichotomy_count (H.filter (fun p => p.2 < 16)) (fun p => p.1) 16

theorem middle_column_count (H : Tile) :
    (ofHoles H).north+(ofHoles H).center+(ofHoles H).south =
      (H.filter (fun p => p.2 = 16)).card := by
  simpa only [ofHoles,Finset.filter_filter,and_comm] using
    trichotomy_count (H.filter (fun p => p.2 = 16)) (fun p => p.1) 16

theorem right_count (H : Tile) :
    (ofHoles H).ne+(ofHoles H).east+(ofHoles H).se =
      (H.filter (fun p => 16 < p.2)).card := by
  simpa only [ofHoles,Finset.filter_filter,and_comm] using
    trichotomy_count (H.filter (fun p => 16 < p.2)) (fun p => p.1) 16

theorem total_ofHoles (H : Tile) : total (ofHoles H) = H.card := by
  have n := top_count H
  have m := middle_row_count H
  have s := bottom_count H
  have all := trichotomy_count H (fun p => p.1) 16
  unfold total
  omega

theorem cap_split_of_holes (H : Tile) (fourteen : H.card=14)
    (corners : cornersAtLeastTwo (ofHoles H))
    (caps : capsAtLeast (ofHoles H) 5) :
    hasCap (ofHoles H) 5 ∨
      (capsAtLeast (ofHoles H) 6 ∧ hasCap (ofHoles H) 6) ∨ sevenShape (ofHoles H) := by
  exact complete_cap_split (ofHoles H) ((total_ofHoles H).trans fourteen) corners caps

theorem seven_no_cross (H : Tile) (shape : sevenShape (ofHoles H)) :
    ∀ p ∈ H, p.1 ≠ 16 ∧ p.2 ≠ 16 := by
  rcases shape with ⟨hn,hw,hc,he,hs,_⟩
  have rzero : (H.filter (fun p => p.1=16)).card=0 := by
    have eq := middle_row_count H
    omega
  have czero : (H.filter (fun p => p.2=16)).card=0 := by
    have eq := middle_column_count H
    omega
  have re := Finset.card_eq_zero.mp rzero
  have ce := Finset.card_eq_zero.mp czero
  intro p hp
  constructor
  · intro eq
    have member : p ∈ H.filter (fun p => p.1=16) := Finset.mem_filter.mpr ⟨hp,eq⟩
    rw [re] at member
    exact Finset.notMem_empty p member
  · intro eq
    have member : p ∈ H.filter (fun p => p.2=16) := Finset.mem_filter.mpr ⟨hp,eq⟩
    rw [ce] at member
    exact Finset.notMem_empty p member

end Packing33Pilot.Budget


/-! Every decoded input is interpreted as a provable physical rule. An invalid
overlap, cut or tag yields a tautology. A bad token can therefore impede
verification but cannot strengthen the problem being proved. -/
namespace Packing33Pilot.P00.Capsule
open Std.Sat Rup

def tautology : Rup.Clause := [(0,false),(0,true)]
theorem tautology_true (v : Nat → Bool) : tautology.eval v=true := by
  cases h : v 0 <;> simp [tautology,CNF.Clause.eval,h]

def spatial : Variable → Bool
  | .place _ | .hole _ => true
  | .counter _ _ => false

def spatialClause (c : CNF.Clause Variable) : Rup.Clause :=
  if c.all (fun l => spatial l.1) then c.relabel varCode else tautology

theorem spatialClause_true (x : Slot → Bool) (c : CNF.Clause Variable)
    (holds : c.eval (valuation x)=true) : (spatialClause c).eval (dimacsValue x)=true := by
  unfold spatialClause
  split
  next geometric =>
    rw [CNF.Clause.eval_relabel]
    obtain ⟨l,hl,on⟩ := List.any_eq_true.mp holds
    apply List.any_eq_true.mpr
    refine ⟨l,hl,?_⟩
    have only := List.all_eq_true.mp geometric l hl
    have agree : dimacsValue x (varCode l.1) = valuation x l.1 := by
      cases h : l.1 with
      | place s => simpa [valuation] using dimacs_place x s
      | hole p => simpa [valuation] using dimacs_hole x p
      | counter p j => simp [h,spatial] at only
    change (dimacsValue x (varCode l.1) == l.2)=true
    rw [agree]
    exact on
  next => exact tautology_true _

inductive Rule where
  | geo (p : Primitive)
  | seed (q : Fin 4) (i : Fin 256)
  | carry (q : Fin 4) (i : Fin 256) (j : Nat)
  | step (q : Fin 4) (i : Fin 256) (j : Nat)
  | overflow (q : Fin 4) (i : Fin 256)
  | pin (p : CellId)
  | cut (c : Cut)
  | invalid

def quadrant (a : Nat) : Fin 4 := ⟨a/256%4,Nat.mod_lt _ (by decide)⟩
def regionIndex (a : Nat) : Fin 256 := ⟨a%256,Nat.mod_lt _ (by decide)⟩

def ruleOf (p : Packet) (t : Tag) : Rule :=
  match t.kind with
  | 0 => .geo (.cover (cellOfCode t.a))
  | 1 => .geo (.conflict (slotOfCode t.a) (slotOfCode (t.a+t.b)))
  | 2 => .geo (.tileHole (slotOfCode t.a) (cellOfCode t.b))
  | 3 => .seed (quadrant t.a) (regionIndex t.a)
  | 4 => .carry (quadrant (t.a/5)) (regionIndex (t.a/5)) (t.a%5)
  | 5 => .step (quadrant (t.a/5)) (regionIndex (t.a/5)) (t.a%5)
  | 6 => .overflow (quadrant t.a) (regionIndex t.a)
  | 7 => .pin (cellOfCode (t.a/2))
  | 8 => match p.cuts[t.a]? with | some c => .cut c | none => .invalid
  | _ => .invalid

def Cut.tree (c : Cut) : PointTree := fun i => (c.nodes[i]?).getD (0,0)

def pointInSlot (t : Slot) (p : CellId) : Bool :=
  let r := (pointOf p).1
  let c := (pointOf p).2
  decide (t.1.val ≤ r ∧ r < t.1.val+3 ∧ t.2.1.val ≤ c ∧ c < t.2.1.val+3 ∧
    (r=t.1.val+2*t.2.2.1.val ∨ c=t.2.1.val+2*t.2.2.2.val))

theorem pointInSlot_iff (t : Slot) (p : CellId) :
    pointInSlot t p = true ↔ pointOf p ∈ slotShape t := by
  rcases t with ⟨r,c,a,b⟩
  simpa [pointInSlot,slotShape] using
    (@mem_shape r.val c.val a.val b.val (pointOf p).1 (pointOf p).2 (by omega) (by omega)).symm

def fastValid : Primitive → Bool
  | .conflict s t => armClash s t
  | .tileHole t p => pointInSlot t p
  | _ => true

theorem fastValid_sound (p : Primitive) (good : fastValid p = true) : p.valid := by
  cases p with
  | conflict s t =>
    have h : s≠t ∧ armOverlap s t := of_decide_eq_true good
    exact ⟨h.1,(armOverlap_iff s t).mp h.2⟩
  | tileHole t p => exact (pointInSlot_iff t p).mp good
  | cover p => trivial
  | seed p => trivial
  | carry p j => trivial
  | step p j => trivial
  | overflow p => trivial

def Rule.clause : Rule → Rup.Clause
  | .geo p => if fastValid p then spatialClause p.clause else tautology
  | .seed q i => [(regionalHole q i,false),(regionalRow q i,true)]
  | .carry q i j =>
    if (0 : Nat) < i.val ∧ j < cap q then [(regionalRow q i-cap q+j,false),(regionalRow q i+j,true)]
    else tautology
  | .step q i j =>
    if (0 : Nat) < i.val ∧ j+1 < cap q then
      [(regionalHole q i,false),(regionalRow q i-cap q+j,false),(regionalRow q i+j+1,true)]
    else tautology
  | .overflow q i =>
    if (0 : Nat) < i.val then [(regionalHole q i,false),(regionalRow q i-1,false)] else tautology
  | .pin p =>
    if (pointOf p).1=16 ∨ (pointOf p).2=16 then [(3845+p.val,false)]
    else if ((pointOf p).1<16 ∧ (pointOf p).2<16) ∨ (16<(pointOf p).1 ∧ 16<(pointOf p).2) then
      [(3845+p.val,decide (pointOf p=(2,3) ∨ pointOf p=(3,0) ∨
        pointOf p=(30,29) ∨ pointOf p=(29,32)))]
    else tautology
  | .cut c =>
    if pointCheck c.target c.tree c.fuel 0 [] then spatialClause (cutClause c.target) else tautology
  | .invalid => tautology

theorem Rule.physical (r : Rule) (x : Slot → Bool) (comp : compatible x)
    (sig : Signature x) (small : (selectedHoles x).card≤14) :
    r.clause.eval (dimacsValue x)=true := by
  cases r with
  | geo p =>
    simp only [Rule.clause]
    split
    next ok => exact spatialClause_true x _ (p.physical (fastValid_sound p ok) comp small)
    next => exact tautology_true _
  | seed q i => exact regional_seed x q i i.isLt
  | carry q i j =>
    simp only [Rule.clause]
    split
    next ok => exact regional_carry x q i j ok.1 i.isLt ok.2
    next => exact tautology_true _
  | step q i j =>
    simp only [Rule.clause]
    split
    next ok => exact regional_step x q i j ok.1 i.isLt ok.2
    next => exact tautology_true _
  | overflow q i =>
    simp only [Rule.clause]
    split
    next ok => exact regional_overflow x sig q i ok i.isLt
    next => exact tautology_true _
  | pin p =>
    simp only [Rule.clause]
    split
    next axis => exact cross_unit x sig p axis
    next =>
      split
      next corner => exact fixed_unit x sig p corner
      next => exact tautology_true _
  | cut c =>
    simp only [Rule.clause]
    split
    next good => exact spatialClause_true x _ (pointCut_physical _ _ _ _ good x comp)
    next => exact tautology_true _
  | invalid => exact tautology_true _

def inputRows (p : Packet) : Array Rup.Clause := p.tags.map fun t => (ruleOf p t).clause

def database (p : Packet) (i : Nat) : Rup.Clause :=
  if h : i < (inputRows p).size then (inputRows p)[i]
  else (p.learned[i-(inputRows p).size]?).getD []

def packetChecked (p : Packet) : Bool :=
  let db := database p
  let m := (inputRows p).size
  Watched.verifyFrom db 8517 p.learned.size m (Watched.prefixState db m 8517)

/-- A successful replay rules out only packings satisfying the p00 signature
and fourteen-hole bound. -/
theorem exclude_of_packet (p : Packet) (ok : packetChecked p=true) :
    ¬ ∃ x, compatible x ∧ Signature x ∧ (selectedHoles x).card≤14 := by
  rintro ⟨x,comp,sig,small⟩
  apply Watched.verifyFrom_sound _ _ _ _ _ ok (dimacsValue x)
  intro i hi
  rw [database,dif_pos hi]
  have hit : i < p.tags.size := by simpa [inputRows] using hi
  simpa only [inputRows,Array.getElem_map] using (ruleOf p p.tags[i]).physical x comp sig small

def serializedChecked (parts : Array String) : Bool :=
  match fromBase64 parts >>= decode with
  | none => false
  | some p => packetChecked p

theorem exclude_of_serialized (parts : Array String) (ok : serializedChecked parts=true) :
    ¬ ∃ x, compatible x ∧ Signature x ∧ (selectedHoles x).card≤14 := by
  cases h : fromBase64 parts >>= decode with
  | none => simp [serializedChecked,h] at ok
  | some p => exact exclude_of_packet p (by simpa only [serializedChecked,h] using ok)

end Packing33Pilot.P00.Capsule

/-! Projection of a registered physical packing to the exhaustive column group enumerator. -/
namespace CapDP.PhysicalProjection
open CapDP.GeometryTransfer
open OMA.S_oeis_a214294
open Packing33Pilot

abbrev ColumnGroup := CapDP.GeometryTransfer.Group

def bitValue (b : Bool) : Nat := if b then 1 else 0

theorem bit_le (b : Bool) : bitValue b ≤ 1 := by cases b <;> decide

def stamp (j : Nat) (g : ColumnGroup) : Tile :=
  (Finset.range 3).biUnion fun d => (lane g d).image (fun r => (r,j+d))

theorem mem_stamp (j : Nat) (g : ColumnGroup) (r c : Nat) :
    (r,c) ∈ stamp j g ↔ ∃ d < 3, c = j+d ∧ r ∈ lane g d := by
  constructor
  · intro h
    obtain ⟨d,hd,hr⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hr
    have hir : i = r := congrArg Prod.fst he
    have hjc : j+d = c := congrArg Prod.snd he
    exact ⟨d,Finset.mem_range.mp hd,hjc.symm,hir ▸ hi⟩
  · rintro ⟨d,hd,rfl,hr⟩
    exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr hd,Finset.mem_image.mpr ⟨r,hr,rfl⟩⟩

theorem mem_stamp_lane (j : Nat) (g : ColumnGroup) (r d : Nat) (hd : d < 3) :
    (r,j+d) ∈ stamp j g ↔ r ∈ lane g d := by
  rw [mem_stamp]
  constructor
  · rintro ⟨q,_,e,h⟩
    have eq : q = d := by omega
    simpa only [eq] using h
  · intro hr
    exact ⟨d,hd,rfl,hr⟩

theorem stamp_tile (j r : Nat) (b q : Bool) :
    stamp j (tile r b q) = vCells r j (bitValue b) (bitValue q) := by
  ext p
  rcases p with ⟨y,c⟩
  rw [mem_stamp, Packing33Pilot.mem_shape (bit_le b) (bit_le q)]
  constructor
  · rintro ⟨d,hd,rfl,hy⟩
    have h := (mem_tile_lane r b q d y hd).mp hy
    cases b <;> cases q <;> simp [bitValue] at * <;> omega
  · rintro ⟨hr,he,hj,hc,harm⟩
    have hd : c-j < 3 := by omega
    refine ⟨c-j,hd,by omega,(mem_tile_lane r b q (c-j) y hd).mpr ⟨hr,he,?_⟩⟩
    cases b <;> cases q <;> simp [bitValue] at * <;> omega

theorem stamp_empty (j : Nat) : stamp j emptyGroup = ∅ := by
  ext p
  rcases p with ⟨r,c⟩
  simp only [mem_stamp, Finset.notMem_empty, iff_false]
  rintro ⟨d,hd,_,h⟩
  interval_cases d <;> simp [lane,emptyGroup] at h

theorem stamp_combine (j : Nat) (x y : ColumnGroup) :
    stamp j (combine x y) = stamp j x ∪ stamp j y := by
  ext p
  rcases p with ⟨r,c⟩
  rw [Finset.mem_union, mem_stamp, mem_stamp, mem_stamp]
  constructor
  · rintro ⟨d,hd,hc,hit⟩
    have h : r ∈ lane x d ∨ r ∈ lane y d := by
      interval_cases d <;> simpa [lane,combine] using hit
    rcases h with a | b
    · exact Or.inl ⟨d,hd,hc,a⟩
    · exact Or.inr ⟨d,hd,hc,b⟩
  · rintro (⟨d,hd,hc,hit⟩ | ⟨d,hd,hc,hit⟩)
    · refine ⟨d,hd,hc,?_⟩
      interval_cases d <;> simp [lane,combine] at * <;> tauto
    · refine ⟨d,hd,hc,?_⟩
      interval_cases d <;> simp [lane,combine] at * <;> tauto

theorem compatible_of_stamps (j : Nat) (a b : ColumnGroup) (h : Disjoint (stamp j a) (stamp j b)) :
    Compatible a b := by
  have atLane (d : Nat) (hd : d < 3) : Disjoint (lane a d) (lane b d) := by
    apply Finset.disjoint_left.mpr
    intro r ar br
    exact Finset.disjoint_left.mp h ((mem_stamp_lane j a r d hd).mpr ar)
      ((mem_stamp_lane j b r d hd).mpr br)
  exact ⟨by simpa [lane] using atLane 0 (by decide),
         by simpa [lane] using atLane 1 (by decide),
         by simpa [lane] using atLane 2 (by decide)⟩

/-- Every physical tile in the family whose normalized footprint occurs
in this candidate list contributes all of its cells. Repetitions are harmless. -/
def poolCover (F : Family) (j : Nat) : List ColumnGroup → Tile
  | [] => ∅
  | t :: ts =>
    if stamp j t ∈ F then stamp j t ∪ poolCover F j ts else poolCover F j ts

theorem mem_poolCover (F : Family) (j : Nat) (pool : List ColumnGroup) (p : Cell) :
    p ∈ poolCover F j pool ↔ ∃ t ∈ pool, stamp j t ∈ F ∧ p ∈ stamp j t := by
  induction pool with
  | nil => simp [poolCover]
  | cons t ts ih =>
    by_cases ht : stamp j t ∈ F
    · simp only [poolCover, if_pos ht, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hp | ⟨s,hs,hF,hp⟩)
        · exact ⟨t,Or.inl rfl,ht,hp⟩
        · exact ⟨s,Or.inr hs,hF,hp⟩
      · rintro ⟨s,rfl | hs,hF,hp⟩
        · exact Or.inl hp
        · exact Or.inr ⟨s,hs,hF,hp⟩
    · simp only [poolCover, if_neg ht, ih, List.mem_cons]
      constructor
      · rintro ⟨s,hs,hF,hp⟩
        exact ⟨s,Or.inr hs,hF,hp⟩
      · rintro ⟨s,rfl | hs,hF,hp⟩
        · exact (ht hF).elim
        · exact ⟨s,hs,hF,hp⟩

theorem actual_selection {F : Family} (valid : IsPacking 33 F) (j : Nat) (pool : List ColumnGroup) :
    ∃ chosen, Selection pool chosen ∧ stamp j (footprint chosen) = poolCover F j pool := by
  induction pool with
  | nil => exact ⟨[],Selection.nil,stamp_empty j⟩
  | cons t ts ih =>
    obtain ⟨chosen,pick,eq⟩ := ih
    by_cases ht : stamp j t ∈ F
    · by_cases old : ∃ s ∈ ts, stamp j s = stamp j t
      · obtain ⟨s,hs,se⟩ := old
        have inc : stamp j t ⊆ poolCover F j ts := by
          intro p hp
          exact (mem_poolCover ..).mpr ⟨s,hs,se.symm ▸ ht,se.symm ▸ hp⟩
        refine ⟨chosen,Selection.skip t pick,?_⟩
        rw [eq,poolCover,if_pos ht]
        exact (sup_eq_right.mpr inc).symm
      · have clear : Disjoint (stamp j t) (stamp j (footprint chosen)) := by
          rw [eq]
          apply Finset.disjoint_left.mpr
          intro p pt pc
          obtain ⟨s,hs,sF,ps⟩ := (mem_poolCover ..).mp pc
          have ne : stamp j t ≠ stamp j s := fun e => old ⟨s,hs,e.symm⟩
          exact Finset.disjoint_left.mp (valid.2 ht sF ne) pt ps
        refine ⟨t::chosen, Selection.take t pick (compatible_of_stamps j _ _ clear), ?_⟩
        rw [footprint,stamp_combine,eq,poolCover,if_pos ht]
    · exact ⟨chosen,Selection.skip t pick,by simpa only [poolCover,if_neg ht] using eq⟩

def columnCover (F : Family) (k j : Nat) : Tile := poolCover F j (columnTiles 33 k j)

theorem column_witness {F : Family} (valid : IsPacking 33 F) (k j : Nat) :
    ∃ chosen, Selection (columnTiles 33 k j) chosen ∧
      stamp j (footprint chosen) = columnCover F k j := actual_selection valid j _

theorem legal_origin {k j : Nat} {g : ColumnGroup} (h : g ∈ columnTiles 33 k j) :
    ∃ r < k, ∃ b q : Bool, g = tile r b q := by
  by_cases fit : j+3 ≤ 33
  · apply (mem_tilesAt_iff ..).mp
    simpa only [columnTiles,if_pos fit] using h
  · simp [columnTiles,fit] at h

theorem distinct_columns {F : Family} (valid : IsPacking 33 F) {k i j : Nat} (ne : i ≠ j) :
    Disjoint (columnCover F k i) (columnCover F k j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  obtain ⟨s,hs,sF,ps⟩ := (mem_poolCover ..).mp hi
  obtain ⟨t,ht,tF,pt⟩ := (mem_poolCover ..).mp hj
  obtain ⟨r,_,b,q,rfl⟩ := legal_origin hs
  obtain ⟨u,_,a,d,rfl⟩ := legal_origin ht
  have diff : stamp i (tile r b q) ≠ stamp j (tile u a d) := by
    intro eq
    rw [stamp_tile,stamp_tile] at eq
    exact ne (Packing33Pilot.anchor_orient_injective (bit_le b) (bit_le q) (bit_le a) (bit_le d) eq).2.1
  exact Finset.disjoint_left.mp (valid.2 sF tF diff) ps pt

/-- Every occupied cap-core cell lies in a legal anchor group whose box
actually meets that column. A witness may use both rows of overhang. -/
theorem covered_core_iff {F : Family} (valid : IsPacking 33 F) {k r c : Nat} (hr : r < k) :
    (r,c) ∈ Packing33Pilot.covered F ↔
    ∃ j, j ≤ c ∧ c < j+3 ∧ (r,c) ∈ columnCover F k j := by
  constructor
  · intro hp
    obtain ⟨s,hs,ps⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i,j,a,b,_,hj,ha,hb,rfl⟩ := valid.1 s hs
    have bounds := (Packing33Pilot.mem_shape ha hb).mp ps
    have hi : i < k := by omega
    refine ⟨j,bounds.2.2.1,bounds.2.2.2.1,?_⟩
    let bottom := decide (a = 1)
    let right := decide (b = 1)
    have bit_of_nat (n : Nat) (bound : n ≤ 1) : bitValue (decide (n=1)) = n := by
      rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;> decide
    have ae : bitValue bottom = a := bit_of_nat a ha
    have be : bitValue right = b := bit_of_nat b hb
    have eq : stamp j (tile i bottom right) = vCells i j a b := by rw [stamp_tile,ae,be]
    exact (mem_poolCover ..).mpr ⟨_,legal_tile_in_column k 33 i j bottom right hi hj,
      eq.symm ▸ hs, eq.symm ▸ ps⟩
  · rintro ⟨j,_,_,hp⟩
    obtain ⟨g,_,hF,hp⟩ := (mem_poolCover ..).mp hp
    exact Finset.mem_biUnion.mpr ⟨stamp j g,hF,hp⟩

noncomputable def chosen {F : Family} (valid : IsPacking 33 F) (k j : Nat) : List ColumnGroup :=
  Classical.choose (column_witness valid k j)

noncomputable def actualGroup {F : Family} (valid : IsPacking 33 F) (k j : Nat) : ColumnGroup :=
  footprint (chosen valid k j)

theorem chosen_selection {F : Family} (valid : IsPacking 33 F) (k j : Nat) :
    Selection (columnTiles 33 k j) (chosen valid k j) :=
  (Classical.choose_spec (column_witness valid k j)).1

theorem actualGroup_stamp {F : Family} (valid : IsPacking 33 F) (k j : Nat) :
    stamp j (actualGroup valid k j) = columnCover F k j :=
  (Classical.choose_spec (column_witness valid k j)).2

/-- `age` is the distance from the current column to the earlier anchor.
At the left boundary an anchor before column zero contributes no cells. -/
noncomputable def aged {F : Family} (valid : IsPacking 33 F) (k c age : Nat) : ColumnGroup :=
  if age ≤ c then actualGroup valid k (c-age) else emptyGroup

theorem aged_hit {F : Family} (valid : IsPacking 33 F) (k c age off r : Nat) (hd : age+off < 3) :
    r ∈ lane (aged valid k c age) (age+off) ↔
      age ≤ c ∧ (r,c+off) ∈ columnCover F k (c-age) := by
  by_cases h : age ≤ c
  · have eq : c-age+(age+off) = c+off := by omega
    rw [aged,if_pos h,and_iff_right h,← actualGroup_stamp valid,← mem_stamp_lane (c-age) _ r (age+off) hd,eq]
  · simp [aged,h,lane,emptyGroup]

theorem disjoint_ages {F : Family} (valid : IsPacking 33 F) (k c a b off : Nat)
    (ne : a ≠ b) (ha : a+off < 3) (hb : b+off < 3) :
    Disjoint (lane (aged valid k c a) (a+off)) (lane (aged valid k c b) (b+off)) := by
  apply Finset.disjoint_left.mpr
  intro r h₁ h₂
  obtain ⟨le₁,m₁⟩ := (aged_hit valid k c a off r ha).mp h₁
  obtain ⟨le₂,m₂⟩ := (aged_hit valid k c b off r hb).mp h₂
  have different : c-a ≠ c-b := by omega
  exact Finset.disjoint_left.mp (distinct_columns valid different) m₁ m₂

theorem core_ages {F : Family} (valid : IsPacking 33 F) (k c r : Nat) (hr : r < k) :
    (r,c) ∈ Packing33Pilot.covered F ↔
      r ∈ (aged valid k c 2).last ∨ r ∈ (aged valid k c 1).middle ∨
      r ∈ (aged valid k c 0).first := by
  have a := aged_hit valid k c 2 0 r (by decide)
  have b := aged_hit valid k c 1 0 r (by decide)
  have d := aged_hit valid k c 0 0 r (by decide)
  simp [lane] at a b d
  rw [covered_core_iff valid hr]
  constructor
  · rintro ⟨j,hj,hright,hit⟩
    rcases (show j+2=c ∨ j+1=c ∨ j=c by omega) with eq | eq | eq
    · apply Or.inl
      apply a.mpr
      exact ⟨by omega, by simpa only [show c-2 = j by omega] using hit⟩
    · apply Or.inr
      apply Or.inl
      apply b.mpr
      exact ⟨by omega, by simpa only [show c-1 = j by omega] using hit⟩
    · exact Or.inr (Or.inr (d.mpr (by simpa only [eq] using hit)))
  · rintro (two | one | zero)
    · obtain ⟨le,hit⟩ := a.mp two
      exact ⟨c-2, by omega, by omega, hit⟩
    · obtain ⟨le,hit⟩ := b.mp one
      exact ⟨c-1, by omega, by omega, hit⟩
    · exact ⟨c,le_rfl,by omega,d.mp zero⟩

def requiredColumn (F : Family) (k c : Nat) : Column :=
  ⟨columnTiles 33 k c, (Finset.range k).filter (fun r => (r,c) ∈ Packing33Pilot.covered F)⟩

theorem actual_fit {F : Family} (valid : IsPacking 33 F) (k c : Nat) :
    PhysicalFit (Finset.range k) (requiredColumn F k c).required
      (aged valid k c 2) (aged valid k c 1) (actualGroup valid k c) := by
  have z : aged valid k c 0 = actualGroup valid k c := by simp [aged]
  rw [←z]
  refine ⟨?_,?_,?_,?_⟩
  · simpa [lane] using disjoint_ages valid k c 2 0 0 (by decide) (by decide) (by decide)
  · simpa [lane] using disjoint_ages valid k c 1 0 0 (by decide) (by decide) (by decide)
  · simpa [lane] using disjoint_ages valid k c 1 0 1 (by decide) (by decide) (by decide)
  · ext r
    simp only [requiredColumn,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hit,hr⟩
      refine ⟨hr,(core_ages valid k c r hr).mpr ?_⟩
      tauto
    · rintro ⟨hr,hit⟩
      have covered := (core_ages valid k c r hr).mp hit
      tauto

def columns (F : Family) (k : Nat) : Nat → Nat → List Column
  | 0, _ => []
  | n+1, c => requiredColumn F k c :: columns F k n (c+1)

theorem actual_schedule {F : Family} (valid : IsPacking 33 F) (k n c : Nat) :
    ∃ output, Schedule (Finset.range k) (aged valid k c 2) (aged valid k c 1) (columns F k n c)
      (pending (aged valid k (c+n) 2) (aged valid k (c+n) 1)) output := by
  induction n generalizing c with
  | zero => exact ⟨[],Schedule.done _ _⟩
  | succ n ih =>
    obtain ⟨out,rest⟩ := ih (c+1)
    have stepA : aged valid k (c+1) 2 = aged valid k c 1 := by
      by_cases pos : 1 ≤ c
      · simp only [aged,if_pos pos,if_pos (show 2 ≤ c+1 by omega),show c+1-2 = c-1 by omega]
      · simp only [aged,if_neg pos,if_neg (show ¬ 2 ≤ c+1 by omega)]
    have stepB : aged valid k (c+1) 1 = actualGroup valid k c := by simp [aged]
    rw [stepA,stepB,show c+1+n = c+(n+1) by omega] at rest
    exact ⟨_,Schedule.step (chosen_selection valid k c) (actual_fit valid k c) rest⟩

private theorem empty_selection {ss : List ColumnGroup} (h : Selection [] ss) : ss = [] := by
  cases h
  rfl

theorem beyond_edge {F : Family} (valid : IsPacking 33 F) (k j : Nat) (noRoom : ¬ j+3 ≤ 33) :
    actualGroup valid k j = emptyGroup := by
  have hs := chosen_selection valid k j
  rw [columnTiles,if_neg noRoom] at hs
  simp only [actualGroup,empty_selection hs,footprint]

/-- Each registered packing supplies an accepting path for its own exact
cap holes. The output records the occupied overhang rows in column order. -/
theorem registered_packing_in_transfer {F : Family} (valid : IsPacking 33 F) (k : Nat) :
    ∃ output, (pending emptyGroup emptyGroup,output) ∈
      evaluate (Finset.range k) (columns F k 33 0) (pending emptyGroup emptyGroup) := by
  obtain ⟨out,path⟩ := actual_schedule valid k 33 0
  have hl₂ : aged valid k 0 2 = emptyGroup := by simp [aged]
  have hl₁ : aged valid k 0 1 = emptyGroup := by simp [aged]
  have hr₂ : aged valid k 33 2 = emptyGroup := by
    simpa only [aged,if_pos (by decide : 2 ≤ 33)] using beyond_edge valid k 31 (by decide)
  have hr₁ : aged valid k 33 1 = emptyGroup := by
    simpa only [aged,if_pos (by decide : 1 ≤ 33)] using beyond_edge valid k 32 (by decide)
  have endpos : 0+33=33 := rfl
  rw [hl₂,hl₁,endpos,hr₂,hr₁] at path
  exact ⟨out,schedule_mem path⟩

end CapDP.PhysicalProjection

#check CapDP.PhysicalProjection.registered_packing_in_transfer

/-! Identify the transfer output with the actual occupation inherited from the upper cap. -/
namespace CapDP.InterfaceProjection
open OMA.S_oeis_a214294 Packing33Pilot CapDP.GeometryTransfer CapDP.PhysicalProjection

def upperCovered (F : Family) (k : Nat) : Tile :=
  (Finset.range 31).biUnion (columnCover F k)

def actualMask (F : Family) (k c : Nat) : Finset Nat :=
  CapDP.LowerTransfer.rowsAt (upperCovered F k) c \ Finset.range k

theorem column_hit_bounds {F : Family} {k j r c : Nat} (hit : (r,c) ∈ columnCover F k j) :
    j < 31 ∧ j ≤ c ∧ c < j+3 := by
  obtain ⟨g,hg,_,hs⟩ := (mem_poolCover ..).mp hit
  obtain ⟨d,hd,hc,_⟩ := (mem_stamp ..).mp hs
  by_cases hj : j+3 ≤ 33
  · omega
  · simp [columnTiles,hj] at hg

theorem upper_ages {F : Family} (valid : IsPacking 33 F) (k c r : Nat) :
    (r,c) ∈ upperCovered F k ↔
      r ∈ (aged valid k c 2).last ∨ r ∈ (aged valid k c 1).middle ∨
      r ∈ (aged valid k c 0).first := by
  have a := aged_hit valid k c 2 0 r (by decide)
  have b := aged_hit valid k c 1 0 r (by decide)
  have d := aged_hit valid k c 0 0 r (by decide)
  simp [lane] at a b d
  constructor
  · intro h
    obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_,hj,hh⟩ := column_hit_bounds hit
    rcases (show j+2=c ∨ j+1=c ∨ j=c by omega) with eq | eq | eq
    · exact Or.inl (a.mpr ⟨by omega,by simpa only [show c-2 = j by omega] using hit⟩)
    · exact Or.inr (Or.inl (b.mpr ⟨by omega,by simpa only [show c-1 = j by omega] using hit⟩))
    · exact Or.inr (Or.inr (d.mpr (by simpa only [eq] using hit)))
  · have fromCol (j : Nat) (h : (r,c) ∈ columnCover F k j) : (r,c) ∈ upperCovered F k :=
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (column_hit_bounds h).1,h⟩
    rintro (h | h | h)
    · exact fromCol _ (a.mp h).2
    · exact fromCol _ (b.mp h).2
    · exact fromCol _ (d.mp h)

theorem emitted_eq_actualMask {F : Family} (valid : IsPacking 33 F) (k c : Nat) :
    emitted (Finset.range k) (pending (aged valid k c 2) (aged valid k c 1)) (actualGroup valid k c) =
      actualMask F k c := by
  have z : aged valid k c 0 = actualGroup valid k c := by simp [aged]
  ext r
  rw [←z]
  simp only [emitted,pending,actualMask,Finset.mem_sdiff,Finset.mem_union,
    CapDP.LowerTransfer.mem_rowsAt,upper_ages valid]
  tauto

theorem mem_actualMask (F : Family) (k c r : Nat) :
    r ∈ actualMask F k c ↔ (r,c) ∈ upperCovered F k ∧ k ≤ r := by
  simp only [actualMask, Finset.mem_sdiff, CapDP.LowerTransfer.mem_rowsAt, Finset.mem_range, not_lt]

theorem overhang_bound {F : Family} {k c r : Nat} (hit : (r,c) ∈ upperCovered F k) :
    r < k+2 := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hit
  obtain ⟨g,hg,_,hp⟩ := (mem_poolCover ..).mp hj
  obtain ⟨row,hrow,b,q,rfl⟩ := legal_origin hg
  rw [stamp_tile] at hp
  have upper := ((Packing33Pilot.mem_shape (bit_le b) (bit_le q)).mp hp).2.1
  omega

theorem physical_interface_rows {F : Family} {c r : Nat} (h : r ∈ actualMask F 16 c) :
    r = 16 ∨ r = 17 := by
  obtain ⟨hit,low⟩ := (mem_actualMask ..).mp h
  have high := overhang_bound hit
  omega

theorem lower_tile_disjoint {F : Family} (valid : IsPacking 33 F) {k i j a b : Nat}
    (ha : a ≤ 1) (hb : b ≤ 1) (hk : k ≤ i) (ht : vCells i j a b ∈ F) :
    Disjoint (vCells i j a b) (upperCovered F k) := by
  apply Finset.disjoint_left.mpr
  intro p hp hu
  obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨g,hg,hF,hp'⟩ := (mem_poolCover ..).mp hc
  obtain ⟨u,hu,bottom,right,rfl⟩ := legal_origin hg
  have ne : vCells i j a b ≠ stamp c (tile u bottom right) := by
    intro eq
    rw [stamp_tile] at eq
    have rowEq := (Packing33Pilot.anchor_orient_injective ha hb (bit_le bottom) (bit_le right) eq).1
    omega
  exact Finset.disjoint_left.mp (valid.2 ht hF ne) hp hp'

def maskColumns (F : Family) (k : Nat) : Nat → Nat → List (Finset Nat)
  | 0, _ => []
  | n+1, c => actualMask F k c :: maskColumns F k n (c+1)

theorem fixed_output_schedule {F : Family} (valid : IsPacking 33 F) (k n c : Nat) :
    Schedule (Finset.range k) (aged valid k c 2) (aged valid k c 1) (columns F k n c)
      (pending (aged valid k (c+n) 2) (aged valid k (c+n) 1)) (maskColumns F k n c) := by
  induction n generalizing c with
  | zero => exact Schedule.done _ _
  | succ n ih =>
    have rest := ih (c+1)
    have stepA : aged valid k (c+1) 2 = aged valid k c 1 := by
      by_cases pos : 1 ≤ c
      · simp only [aged,if_pos pos,if_pos (show 2 ≤ c+1 by omega),show c+1-2 = c-1 by omega]
      · simp only [aged,if_neg pos,if_neg (show ¬ 2 ≤ c+1 by omega)]
    have stepB : aged valid k (c+1) 1 = actualGroup valid k c := by simp [aged]
    rw [stepA,stepB,show c+1+n = c+(n+1) by omega] at rest
    rw [maskColumns,← emitted_eq_actualMask valid k c]
    exact Schedule.step (chosen_selection valid k c) (actual_fit valid k c) rest

/-- The exact physical inherited interface occurs among the transfer outputs of any registered packing. -/
theorem registered_interface_in_transfer {F : Family} (valid : IsPacking 33 F) (k : Nat) :
    (pending emptyGroup emptyGroup,maskColumns F k 33 0) ∈
      evaluate (Finset.range k) (columns F k 33 0) (pending emptyGroup emptyGroup) := by
  have path := fixed_output_schedule valid k 33 0
  have hl₂ : aged valid k 0 2 = emptyGroup := by simp [aged]
  have hl₁ : aged valid k 0 1 = emptyGroup := by simp [aged]
  have hr₂ : aged valid k 33 2 = emptyGroup := by
    simpa only [aged,if_pos (by decide : 2 ≤ 33)] using beyond_edge valid k 31 (by decide)
  have hr₁ : aged valid k 33 1 = emptyGroup := by
    simpa only [aged,if_pos (by decide : 1 ≤ 33)] using beyond_edge valid k 32 (by decide)
  rw [hl₂,hl₁,show 0+33=33 by decide,hr₂,hr₁] at path
  exact schedule_mem path

end CapDP.InterfaceProjection

#check CapDP.InterfaceProjection.registered_interface_in_transfer

namespace CapDP.PhysicalProjection
open OMA.S_oeis_a214294 Packing33Pilot

theorem mem_required_iff_not_hole (F : Family) (k c r : Nat) (hk : k ≤ 33) (hc : c < 33) :
    r ∈ (requiredColumn F k c).required ↔ r < k ∧ (r,c) ∉ Packing33Pilot.holes 33 F := by
  simp only [requiredColumn,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hr,hit⟩
    exact ⟨hr,fun hole => (Finset.mem_sdiff.mp hole).2 hit⟩
  · rintro ⟨hr,no⟩
    refine ⟨hr,?_⟩
    by_contra miss
    have inside : (r,c) ∈ Packing33Pilot.board 33 := Packing33Pilot.mem_board.mpr ⟨by omega,hc⟩
    exact no (Finset.mem_sdiff.mpr ⟨inside,miss⟩)

theorem required_eq_hole_complement (F : Family) (k c : Nat) (hk : k ≤ 33) (hc : c < 33) :
    (requiredColumn F k c).required =
      Finset.range k \ CapDP.LowerTransfer.rowsAt (Packing33Pilot.holes 33 F) c := by
  ext r
  rw [mem_required_iff_not_hole F k c r hk hc]
  simp only [Finset.mem_sdiff, Finset.mem_range, CapDP.LowerTransfer.mem_rowsAt]

end CapDP.PhysicalProjection

#check CapDP.PhysicalProjection.required_eq_hole_complement

/-! The cap-six alternative admits a representative of one of these three
hole types even when the initially chosen cap has the (2,2;2) pattern. -/
namespace Packing33Pilot.Budget

def sixType (a b spine : Nat) : Prop :=
  (a=2 ∧ b=4 ∧ spine=0) ∨ (a=4 ∧ b=2 ∧ spine=0) ∨
  (a=3 ∧ b=3 ∧ spine=0) ∨ (a=2 ∧ b=3 ∧ spine=1) ∨
  (a=3 ∧ b=2 ∧ spine=1)

instance (a b spine : Nat) : Decidable (sixType a b spine) := by
  unfold sixType
  infer_instance

theorem five_type (a b spine : Nat) (ha : 2≤a) (hb : 2≤b)
    (sum : a+spine+b=5) :
    (a=2 ∧ b=2 ∧ spine=1) ∨
      (a=2 ∧ b=3 ∧ spine=0) ∨ (a=3 ∧ b=2 ∧ spine=0) := by omega

theorem six_type_or_double_spine (a b spine : Nat) (ha : 2≤a) (hb : 2≤b)
    (sum : a+spine+b=6) :
    sixType a b spine ∨ (a=2 ∧ b=2 ∧ spine=2) := by
  unfold sixType
  omega

theorem sixType_symm (a b spine : Nat) : sixType a b spine ↔ sixType b a spine := by
  unfold sixType
  tauto

/-- Once a six-hole cap has two holes in each corner and two on its spine,
the opposite side budgets force another six-hole cap with an asymmetric corner pair. -/
theorem double_spine_replacement (c d u v middle spine : Nat)
    (hc : 2 ≤ c) (hd : 2 ≤ d)
    (total : u+v+middle+c+spine+d=8)
    (left : 4 ≤ u+c) (right : 4 ≤ v+d) (opposite : 6 ≤ c+spine+d) :
    sixType 2 c u ∨ sixType 2 d v := by
  have halves : u+c=4 ∧ v+d=4 ∧ middle=0 ∧ spine=0 := by omega
  by_cases high : 3 ≤ c
  · left
    have cases : c=3 ∨ c=4 := by omega
    rcases cases with rfl | rfl
    · have hu : u=1 := by omega
      subst u
      decide
    · have hu : u=0 := by omega
      subst u
      decide
  · right
    have cases : d=3 ∨ d=4 := by omega
    rcases cases with rfl | rfl
    · have hv : v=1 := by omega
      subst v
      decide
    · have hv : v=0 := by omega
      subst v
      decide

theorem representative_six_type (q : Counts) (holes : total q=14)
    (corners : cornersAtLeastTwo q) (caps : capsAtLeast q 6) (attained : hasCap q 6) :
    sixType q.nw q.ne q.north ∨ sixType q.sw q.se q.south ∨
      sixType q.nw q.sw q.west ∨ sixType q.ne q.se q.east := by
  obtain ⟨hnw,hne,hsw,hse⟩ := corners
  obtain ⟨top,bottom,left,right⟩ := caps
  dsimp [total] at holes
  rcases attained with atTop | atBottom | atLeft | atRight
  · rcases six_type_or_double_spine q.nw q.ne q.north hnw hne atTop with good | ⟨a,b,s⟩
    · exact Or.inl good
    · have replacement := double_spine_replacement q.sw q.se q.west q.east q.center q.south
        hsw hse (by omega) (by omega) (by omega) bottom
      rcases replacement with good | good
      · exact Or.inr (Or.inr (Or.inl (by simpa only [a] using good)))
      · exact Or.inr (Or.inr (Or.inr (by simpa only [b] using good)))
  · rcases six_type_or_double_spine q.sw q.se q.south hsw hse atBottom with good | ⟨a,b,s⟩
    · exact Or.inr (Or.inl good)
    · have replacement := double_spine_replacement q.nw q.ne q.west q.east q.center q.north
        hnw hne (by omega) (by omega) (by omega) top
      rcases replacement with good | good
      · have good' := (sixType_symm 2 q.nw q.west).mp good
        exact Or.inr (Or.inr (Or.inl (by simpa only [a] using good')))
      · have good' := (sixType_symm 2 q.ne q.east).mp good
        exact Or.inr (Or.inr (Or.inr (by simpa only [b] using good')))
  · rcases six_type_or_double_spine q.nw q.sw q.west hnw hsw atLeft with good | ⟨a,b,s⟩
    · exact Or.inr (Or.inr (Or.inl good))
    · have replacement := double_spine_replacement q.ne q.se q.north q.south q.center q.east
        hne hse (by omega) (by omega) (by omega) right
      rcases replacement with good | good
      · exact Or.inl (by simpa only [a] using good)
      · exact Or.inr (Or.inl (by simpa only [b] using good))
  · rcases six_type_or_double_spine q.ne q.se q.east hne hse atRight with good | ⟨a,b,s⟩
    · exact Or.inr (Or.inr (Or.inr good))
    · have replacement := double_spine_replacement q.nw q.sw q.north q.south q.center q.west
        hnw hsw (by omega) (by omega) (by omega) left
      rcases replacement with good | good
      · have good' := (sixType_symm 2 q.nw q.north).mp good
        exact Or.inl (by simpa only [a] using good')
      · have good' := (sixType_symm 2 q.sw q.south).mp good
        exact Or.inr (Or.inl (by simpa only [b] using good'))

end Packing33Pilot.Budget

#check Packing33Pilot.Budget.representative_six_type

/-! Executable bit-mask refinement of exact open-column group selection and transitions. -/
namespace CapDP.BitTransfer
open CapDP.GeometryTransfer
abbrev CG := CapDP.GeometryTransfer.Group

def encode (s : Rows) : Nat := Finset.fold (· ||| ·) 0 (fun r => 2^r) s

theorem bit_encode (s : Rows) (r : Nat) : (encode s).testBit r = true ↔ r ∈ s := by
  induction s using Finset.induction_on with
  | empty => simp [encode]
  | @insert a s ha ih =>
    have fold : encode (insert a s) = (2^a ||| encode s) := Finset.fold_insert ha
    rw [fold]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      Finset.mem_insert, ih]
    exact or_congr eq_comm Iff.rfl

private theorem bool_eq_of_true {a b : Bool} (h : (a = true ↔ b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem encode_injective : Function.Injective encode := by
  intro a b eq
  ext r
  rw [← bit_encode,← bit_encode,eq]

theorem encode_or (a b : Rows) : encode (a ∪ b) = (encode a ||| encode b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  apply bool_eq_of_true
  rw [bit_encode, Nat.testBit_or, Bool.or_eq_true, bit_encode, bit_encode, Finset.mem_union]

theorem encode_and (a b : Rows) : encode (a ∩ b) = (encode a &&& encode b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  apply bool_eq_of_true
  rw [bit_encode, Nat.testBit_and, Bool.and_eq_true, bit_encode, bit_encode, Finset.mem_inter]

theorem encode_range (h : Nat) : encode (Finset.range h) = 2^h-1 := by
  apply Nat.eq_of_testBit_eq
  intro r
  apply bool_eq_of_true
  rw [bit_encode,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,Finset.mem_range]

theorem encode_empty : encode ∅ = 0 := by simp [encode]

theorem disjoint_iff_zero (a b : Rows) : Disjoint a b ↔ (encode a &&& encode b) = 0 := by
  rw [←encode_and,←encode_empty,encode_injective.eq_iff]
  exact Finset.disjoint_iff_inter_eq_empty

structure Bits where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

def pack (g : CG) : Bits := ⟨encode g.first,encode g.middle,encode g.last⟩
def add (a b : Bits) : Bits := ⟨a.x ||| b.x,a.y ||| b.y,a.z ||| b.z⟩
def Clear (a b : Bits) : Prop := (a.x &&& b.x)=0 ∧ (a.y &&& b.y)=0 ∧ (a.z &&& b.z)=0
instance (a b : Bits) : Decidable (Clear a b) := by unfold Clear; infer_instance

theorem pack_combine (a b : CG) : pack (combine a b) = add (pack a) (pack b) := by
  simp only [pack, combine, add, encode_or]

theorem pack_clear (a b : CG) : Clear (pack a) (pack b) ↔ Compatible a b := by
  simp only [Clear,pack,Compatible,←disjoint_iff_zero]

/-- Linear append/filter at each of the 4h placement stages. Coincident
physical footprints may be present more than once in the returned list. -/
def enumerate : List CG → List Bits
  | [] => [pack emptyGroup]
  | t :: ts =>
    let prior := enumerate ts
    prior ++ (prior.filter (fun g => decide (Clear (pack t) g))).map (add (pack t))

theorem enumerate_spec (pool : List CG) (v : Bits) :
    v ∈ enumerate pool ↔ ∃ g ∈ groups pool, pack g = v := by
  induction pool generalizing v with
  | nil => simp [enumerate,groups,eq_comm]
  | cons t ts ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with keep | ins
      · obtain ⟨g,hg,eq⟩ := (ih _).mp keep
        exact ⟨g,Finset.mem_union_left _ hg,eq⟩
      · obtain ⟨p,hp,eq⟩ := List.mem_map.mp ins
        obtain ⟨prior,clear⟩ := List.mem_filter.mp hp
        obtain ⟨g,hg,rfl⟩ := (ih _).mp prior
        refine ⟨combine t g,Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨g,Finset.mem_filter.mpr ⟨hg,(pack_clear t g).mp (of_decide_eq_true clear)⟩,rfl⟩),?_⟩
        exact (pack_combine t g).trans eq
    · rintro ⟨g,hg,rfl⟩
      rw [groups] at hg
      rcases Finset.mem_union.mp hg with keep | ins
      · exact List.mem_append.mpr (Or.inl ((ih _).mpr ⟨g,keep,rfl⟩))
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ins
        obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ha
        apply List.mem_append.mpr
        apply Or.inr
        exact List.mem_map.mpr ⟨pack a,List.mem_filter.mpr
          ⟨(ih _).mpr ⟨a,hm,rfl⟩,decide_eq_true ((pack_clear t a).mpr hc)⟩,(pack_combine t a).symm⟩

/-- Persistent binary radix index. Insert and lookup visit exactly the
number of bits in a key, independent of the number of occupied groups. -/
inductive Trie where
  | nil
  | node (items : List Bits) (zero one : Trie)

def entries : Trie → List Bits | .nil => [] | .node a _ _ => a
def zeroChild : Trie → Trie | .nil => .nil | .node _ a _ => a
def oneChild : Trie → Trie | .nil => .nil | .node _ _ a => a

def put : List Bool → Bits → Trie → Trie
  | [], g, t => .node (g::entries t) (zeroChild t) (oneChild t)
  | false::ks, g, t => .node (entries t) (put ks g (zeroChild t)) (oneChild t)
  | true::ks, g, t => .node (entries t) (zeroChild t) (put ks g (oneChild t))

def get : List Bool → Trie → List Bits
  | [], t => entries t
  | false::ks, t => get ks (zeroChild t)
  | true::ks, t => get ks (oneChild t)

theorem get_nil (k : List Bool) : get k .nil = [] := by
  induction k with
  | nil => rfl
  | cons b bs ih => cases b <;> exact ih

theorem get_put (key wanted : List Bool) (g : Bits) (t : Trie) :
    get wanted (put key g t) = if key=wanted then g::get wanted t else get wanted t := by
  induction key generalizing wanted t with
  | nil =>
    cases wanted with
    | nil => rfl
    | cons b bs => cases b <;> simp [put,get,zeroChild,oneChild]
  | cons bit rest ih =>
    cases wanted with
    | nil => cases bit <;> simp [put,get,entries]
    | cons b bs =>
      cases bit <;> cases b <;> simp [put,get,zeroChild,oneChild,ih]

def rowKey (height mask : Nat) : List Bool := (List.range height).map mask.testBit

def need (height target now : Nat) : List Bool :=
  (List.range height).map fun i => target.testBit i && !now.testBit i

def indexFrom (height : Nat) (pool : List Bits) (start : Trie) : Trie :=
  pool.foldl (fun t g => put (rowKey height g.x) g t) start

theorem indexFrom_spec (height : Nat) (pool : List Bits) (t : Trie) (wanted : List Bool) (g : Bits) :
    g ∈ get wanted (indexFrom height pool t) ↔
      g ∈ get wanted t ∨ g ∈ pool ∧ rowKey height g.x = wanted := by
  induction pool generalizing t with
  | nil => simp [indexFrom]
  | cons p ps ih =>
    change (g ∈ get wanted (indexFrom height ps (put (rowKey height p.x) p t))) ↔ _
    rw [ih,get_put]
    by_cases eq : rowKey height p.x = wanted
    · rw [if_pos eq]
      simp only [List.mem_cons]
      aesop
    · rw [if_neg eq]
      simp only [List.mem_cons]
      aesop

structure Carry where
  x : Nat
  y : Nat
  deriving DecidableEq

def packState (s : Boundary) : Carry := ⟨encode s.now,encode s.next⟩
def takeStep (s : Carry) (g : Bits) : Carry := ⟨s.y ||| g.y,g.z⟩

def Okay (h target : Nat) (s : Carry) (g : Bits) : Prop :=
  (s.x &&& g.x)=0 ∧ (s.y &&& g.y)=0 ∧ ((s.x ||| g.x) &&& (2^h-1))=target
instance (h target : Nat) (s : Carry) (g : Bits) : Decidable (Okay h target s g) := by
  unfold Okay
  infer_instance

theorem takeStep_refines (s : Boundary) (g : CG) :
    takeStep (packState s) (pack g) = packState (advance s g) := by
  simp only [takeStep,packState,pack,advance,encode_or]

theorem okay_iff_fits (h : Nat) (target : Rows) (s : Boundary) (g : CG) :
    Okay h (encode target) (packState s) (pack g) ↔ Fits (Finset.range h) target s g := by
  simp only [Okay,packState,pack,Fits]
  rw [←disjoint_iff_zero s.now g.first,←disjoint_iff_zero s.next g.middle,
    ←encode_range h,←encode_or s.now g.first,←encode_and (s.now ∪ g.first) (Finset.range h),
    encode_injective.eq_iff]

theorem fit_key (h : Nat) (target : Rows) (s : Boundary) (g : CG)
    (fit : Fits (Finset.range h) target s g) :
    rowKey h (pack g).x = need h (encode target) (packState s).x := by
  apply List.map_congr_left
  intro r hr
  have inside : r ∈ Finset.range h := Finset.mem_range.mpr (List.mem_range.mp hr)
  have covered : r ∈ target ↔ r ∈ s.now ∨ r ∈ g.first := by
    rw [←fit.2.2,Finset.mem_inter,Finset.mem_union]
    exact and_iff_left inside
  have old := bit_encode s.now r
  have first := bit_encode g.first r
  have required := bit_encode target r
  have disj : r ∈ s.now → r ∈ g.first → False := fun a b => Finset.disjoint_left.mp fit.1 a b
  change (encode g.first).testBit r = ((encode target).testBit r && !(encode s.now).testBit r)
  cases e₁ : (encode g.first).testBit r <;> cases e₂ : (encode target).testBit r <;>
    cases e₃ : (encode s.now).testBit r <;> simp_all

def matching (h target : Nat) (s : Carry) (index : Trie) : List Bits :=
  (get (need h target s.x) index).filter fun g => decide (Okay h target s g)

theorem matching_spec (h : Nat) (pool : List CG) (target : Rows) (s : Boundary) (v : Bits) :
    v ∈ matching h (encode target) (packState s) (indexFrom h (enumerate pool) .nil) ↔
      ∃ g ∈ groups pool, Fits (Finset.range h) target s g ∧ pack g = v := by
  constructor
  · intro hv
    obtain ⟨hm,ok⟩ := List.mem_filter.mp hv
    rw [indexFrom_spec,get_nil] at hm
    rcases hm with emp | ⟨en,_⟩
    · simp at emp
    · obtain ⟨g,hg,rfl⟩ := (enumerate_spec ..).mp en
      exact ⟨g,hg,(okay_iff_fits ..).mp (of_decide_eq_true ok),rfl⟩
  · rintro ⟨g,hg,fit,rfl⟩
    apply List.mem_filter.mpr
    refine ⟨(indexFrom_spec ..).mpr (Or.inr ⟨(enumerate_spec ..).mpr ⟨g,hg,rfl⟩,
      fit_key h target s g fit⟩),decide_eq_true ((okay_iff_fits ..).mpr fit)⟩

theorem encode_sdiff (a b : Rows) : encode (a \ b) = (encode a ^^^ (encode a &&& encode b)) := by
  apply Nat.eq_of_testBit_eq
  intro r
  have diff := bit_encode (a \ b) r
  have x := bit_encode a r
  have y := bit_encode b r
  rw [Finset.mem_sdiff] at diff
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases h₁ : (encode a).testBit r <;> cases h₂ : (encode b).testBit r <;>
    cases h₃ : (encode (a \ b)).testBit r <;> simp_all

def overhang (h : Nat) (s : Carry) (g : Bits) : Nat :=
  let total := s.x ||| g.x
  total ^^^ (total &&& (2^h-1))

theorem overhang_refines (h : Nat) (s : Boundary) (g : CG) :
    overhang h (packState s) (pack g) = encode (emitted (Finset.range h) s g) := by
  simp only [overhang,packState,pack,emitted,encode_sdiff,encode_range,encode_or]

def transitions (h target : Nat) (s : Carry) (index : Trie) : List (Carry × Nat) :=
  (matching h target s index).map (fun g => (takeStep s g,overhang h s g))

theorem transitions_spec (h : Nat) (pool : List CG) (target : Rows) (s : Boundary) (p : Carry × Nat) :
    p ∈ transitions h (encode target) (packState s) (indexFrom h (enumerate pool) .nil) ↔
      ∃ g ∈ groups pool, Fits (Finset.range h) target s g ∧
        (packState (advance s g),encode (emitted (Finset.range h) s g)) = p := by
  constructor
  · intro hp
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hp
    obtain ⟨g,hg,fit,rfl⟩ := (matching_spec ..).mp hv
    exact ⟨g,hg,fit,by simpa only [takeStep_refines,overhang_refines] using eq⟩
  · rintro ⟨g,hg,fit,rfl⟩
    exact List.mem_map.mpr ⟨pack g,(matching_spec ..).mpr ⟨g,hg,fit,rfl⟩,
      by simp only [takeStep_refines,overhang_refines]⟩

theorem three_row_group_control : (enumerate (tilesAt 3)).length = 19 := by decide

theorem three_row_transition_control :
    (transitions 3 7 ⟨0,0⟩ (indexFrom 3 (enumerate (tilesAt 3)) .nil)).length = 5 := by decide

end CapDP.BitTransfer

#check CapDP.BitTransfer.transitions_spec

/-! Finite upper frontiers with exact optional observations of the overhang. -/
namespace CapDP.BitFrontier
open CapDP.GeometryTransfer CapDP.BitTransfer

structure Stage (height : Nat) where
  column : Column
  target : Nat
  index : Trie
  expected : Option Nat
  target_ok : target = encode column.required
  index_ok : index = indexFrom height (enumerate column.pool) .nil

def Allows (o : Option Nat) (v : Nat) : Prop := o = none ∨ o = some v
instance (o : Option Nat) (v : Nat) : Decidable (Allows o v) := by unfold Allows; infer_instance

def moves {h : Nat} (c : Stage h) (s : Carry) : List Carry :=
  ((transitions h c.target s c.index).filter (fun z => decide (Allows c.expected z.2))).map Prod.fst

theorem moves_spec {h : Nat} (c : Stage h) (s : Boundary) (u : Carry) :
    u ∈ moves c (packState s) ↔ ∃ g ∈ groups c.column.pool,
      Fits (Finset.range h) c.column.required s g ∧
      Allows c.expected (encode (emitted (Finset.range h) s g)) ∧
      packState (advance s g) = u := by
  constructor
  · intro hu
    obtain ⟨⟨v,bits⟩,hf,eq⟩ := List.mem_map.mp hu
    obtain ⟨hm,allow⟩ := List.mem_filter.mp hf
    rw [c.target_ok,c.index_ok] at hm
    obtain ⟨g,hg,fit,hpair⟩ := (transitions_spec ..).mp hm
    have hv : packState (advance s g) = v := congrArg Prod.fst hpair
    have he : encode (emitted (Finset.range h) s g) = bits := congrArg Prod.snd hpair
    exact ⟨g,hg,fit,he.symm ▸ of_decide_eq_true allow,hv.trans eq⟩
  · rintro ⟨g,hg,fit,allow,rfl⟩
    apply List.mem_map.mpr
    refine ⟨(_,encode (emitted (Finset.range h) s g)),List.mem_filter.mpr ⟨?_,decide_eq_true allow⟩,rfl⟩
    rw [c.target_ok,c.index_ok]
    exact (transitions_spec ..).mpr ⟨g,hg,fit,rfl⟩

def pushDifferent (acc : List Carry) (p : Carry) : List Carry :=
  if acc.head? = some p then acc else p::acc

theorem mem_pushDifferent (acc : List Carry) (p z : Carry) :
    z ∈ pushDifferent acc p ↔ z = p ∨ z ∈ acc := by
  cases acc with
  | nil => simp [pushDifferent]
  | cons a as =>
    by_cases eq : a = p
    · subst a
      simp [pushDifferent]
    · simp [pushDifferent,eq]

def smaller (a b : Carry) : Bool := decide (a.x < b.x ∨ (a.x=b.x ∧ a.y≤b.y))

/-- Sorting puts equal carries next to each other; coalescing them is linear.
Membership preservation does not depend on any ordering assumption. -/
def canonical (s : List Carry) : List Carry := (s.mergeSort smaller).foldl pushDifferent []

theorem fold_members (s acc : List Carry) (z : Carry) :
    z ∈ s.foldl pushDifferent acc ↔ z ∈ s ∨ z ∈ acc := by
  induction s generalizing acc with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons,ih,mem_pushDifferent,List.mem_cons]
    tauto

theorem canonical_mem (s : List Carry) (z : Carry) : z ∈ canonical s ↔ z ∈ s := by
  rw [canonical,fold_members]
  simp only [List.not_mem_nil,or_false]
  exact (List.mergeSort_perm ..).mem_iff

def frontier {h : Nat} : List (Stage h) → List Carry → List Carry
  | [], states => states
  | c::cs, states => frontier cs (canonical (states.flatMap (moves c)))

def Path {h : Nat} : List (Stage h) → Carry → Carry → Prop
  | [], s, z => s = z
  | c::cs, s, z => ∃ t ∈ moves c s, Path cs t z

theorem frontier_iff {h : Nat} (cs : List (Stage h)) (ss : List Carry) (z : Carry) :
    z ∈ frontier cs ss ↔ ∃ s ∈ ss, Path cs s z := by
  induction cs generalizing ss with
  | nil => simp [frontier,Path]
  | cons c cs ih =>
    rw [frontier,ih]
    constructor
    · rintro ⟨t,ht,more⟩
      obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp ((canonical_mem ..).mp ht)
      exact ⟨s,hs,t,hm,more⟩
    · rintro ⟨s,hs,t,hm,more⟩
      exact ⟨t,(canonical_mem ..).mpr (List.mem_flatMap.mpr ⟨s,hs,hm⟩),more⟩

def Observed {h : Nat} : List (Stage h) → List Rows → Prop
  | [], [] => True
  | c::cs, r::rs => Allows c.expected (encode r) ∧ Observed cs rs
  | _, _ => False

theorem path_iff_physical {h : Nat} (cs : List (Stage h)) (s : Boundary) (z : Carry) :
    Path cs (packState s) z ↔ ∃ finish out,
      (finish,out) ∈ evaluate (Finset.range h) (cs.map Stage.column) s ∧
      packState finish = z ∧ Observed cs out := by
  induction cs generalizing s with
  | nil =>
    constructor
    · intro eq
      exact ⟨s,[],Finset.mem_singleton_self _,eq,True.intro⟩
    · rintro ⟨finish,out,hp,eq,_⟩
      have pair : (finish,out) = (s,[]) := Finset.mem_singleton.mp hp
      exact (congrArg packState (congrArg Prod.fst pair)).symm.trans eq
  | cons c cs ih =>
    constructor
    · rintro ⟨t,hm,more⟩
      obtain ⟨g,hg,fit,allow,rfl⟩ := (moves_spec ..).mp hm
      obtain ⟨finish,tail,ht,zeq,obs⟩ := (ih _).mp more
      refine ⟨finish,emitted (Finset.range h) s g :: tail,?_,zeq,allow,obs⟩
      apply Finset.mem_biUnion.mpr
      exact ⟨g, Finset.mem_filter.mpr ⟨hg,fit⟩,Finset.mem_image.mpr ⟨(finish,tail),ht,rfl⟩⟩
    · rintro ⟨finish,out,hp,zeq,obs⟩
      obtain ⟨g,hg,hm⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨inPool,fit⟩ := Finset.mem_filter.mp hg
      obtain ⟨⟨f,tail⟩,ht,eq⟩ := Finset.mem_image.mp hm
      cases eq
      rcases obs with ⟨allow,more⟩
      exact ⟨packState (advance s g),(moves_spec ..).mpr ⟨g,inPool,fit,allow,rfl⟩,
        (ih _).mpr ⟨f,tail,ht,zeq,more⟩⟩

theorem frontier_singleton_spec {h : Nat} (cs : List (Stage h)) (s : Boundary) (z : Carry) :
    z ∈ frontier cs [packState s] ↔ ∃ finish out,
      (finish,out) ∈ evaluate (Finset.range h) (cs.map Stage.column) s ∧
      packState finish = z ∧ Observed cs out := by
  constructor
  · intro result
    obtain ⟨t,ht,path⟩ := (frontier_iff ..).mp result
    have eq : t = packState s := by simpa using ht
    subst t
    exact (path_iff_physical ..).mp path
  · intro physical
    exact (frontier_iff ..).mpr ⟨packState s,by simp,(path_iff_physical ..).mpr physical⟩

end CapDP.BitFrontier

#check CapDP.BitFrontier.frontier_singleton_spec

/-! Exact physical symmetries of the registered board. Maps act on every tile
and every covered cell; no orbit quotient or symmetry restriction is introduced. -/
namespace Packing33Pilot.Symmetry
open OMA.S_oeis_a214294

theorem legal_subset {s : Tile} (hs : s ∈ placements 33) : s ⊆ board 33 := by
  obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hs
  rintro ⟨r,c⟩ hp
  have h := (mem_shape ha hb).mp hp
  apply mem_board.mpr
  dsimp
  omega

structure Reflection where
  point : Cell → Cell
  inside : ∀ p ∈ board 33, point p ∈ board 33
  twice : ∀ p ∈ board 33, point (point p) = p
  legal : ∀ s ∈ placements 33, s.image point ∈ placements 33

def transform (m : Reflection) (F : Family) : Family :=
  F.image (fun s => s.image m.point)

theorem point_injective (m : Reflection) {p q : Cell}
    (hp : p ∈ board 33) (hq : q ∈ board 33) (eq : m.point p = m.point q) : p = q :=
  (m.twice p hp).symm.trans ((congrArg m.point eq).trans (m.twice q hq))

theorem image_twice (m : Reflection) {H : Tile} (sub : H ⊆ board 33) :
    (H.image m.point).image m.point = H := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    rw [m.twice r (sub hr)] at eq
    exact eq ▸ hr
  · intro hp
    exact Finset.mem_image.mpr ⟨m.point p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,
      m.twice p (sub hp)⟩

theorem transform_packing (m : Reflection) {F : Family} (hF : IsPacking 33 F) :
    IsPacking 33 (transform m F) := by
  constructor
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    exact m.legal t (hF.1 t ht)
  · intro s hs t ht ne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hq
    have eq := point_injective m (legal_subset (hF.1 u hu) ha)
      (legal_subset (hF.1 v hv) hb) (ea.trans eb.symm)
    subst b
    exact Finset.disjoint_left.mp (hF.2 hu hv
      (fun same => ne (congrArg (fun z : Tile => z.image m.point) same))) ha hb

theorem covered_transform (m : Reflection) (F : Family) :
    covered (transform m F) = (covered F).image m.point := by
  ext p
  constructor
  · intro hp
    obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨q,Finset.mem_biUnion.mpr ⟨t,ht,hq⟩,eq⟩
  · intro hp
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hp
    obtain ⟨t,ht,hq⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_biUnion.mpr ⟨t.image m.point,
      Finset.mem_image.mpr ⟨t,ht,rfl⟩,Finset.mem_image.mpr ⟨q,hq,eq⟩⟩

theorem covered_iff (m : Reflection) {F : Family} (hF : IsPacking 33 F)
    {p : Cell} (hp : p ∈ board 33) :
    m.point p ∈ covered (transform m F) ↔ p ∈ covered F := by
  rw [covered_transform]
  constructor
  · intro hit
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hit
    exact point_injective m (covered_subset hF hq) hp eq ▸ hq
  · intro hit
    exact Finset.mem_image.mpr ⟨p,hit,rfl⟩

theorem hole_iff (m : Reflection) {F : Family} (hF : IsPacking 33 F)
    {p : Cell} (hp : p ∈ board 33) :
    m.point p ∈ holes 33 (transform m F) ↔ p ∈ holes 33 F := by
  simp only [holes,Finset.mem_sdiff,m.inside p hp,hp,true_and,covered_iff m hF hp]

theorem holes_transform (m : Reflection) {F : Family} (hF : IsPacking 33 F) :
    holes 33 (transform m F) = (holes 33 F).image m.point := by
  ext p
  constructor
  · intro hp
    have bp := (Finset.mem_sdiff.mp hp).1
    have rev : m.point p ∈ holes 33 F := by
      apply (hole_iff m hF (m.inside p bp)).mp
      simpa only [m.twice p bp] using hp
    exact Finset.mem_image.mpr ⟨m.point p,rev,m.twice p bp⟩
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (hole_iff m hF (Finset.mem_sdiff.mp hq).1).mpr hq

theorem holes_card (m : Reflection) {F : Family} (hF : IsPacking 33 F) :
    (holes 33 (transform m F)).card = (holes 33 F).card := by
  rw [holes_transform m hF]
  apply Finset.card_image_of_injOn
  intro p hp q hq eq
  exact point_injective m (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1 eq

theorem family_card (m : Reflection) {F : Family} (hF : IsPacking 33 F) :
    (transform m F).card = F.card := by
  apply Finset.card_image_of_injOn
  intro s hs t ht eq
  calc
    s = (s.image m.point).image m.point := (image_twice m (legal_subset (hF.1 s hs))).symm
    _ = (t.image m.point).image m.point := congrArg (fun z : Tile => z.image m.point) eq
    _ = t := image_twice m (legal_subset (hF.1 t ht))

def transposePoint (p : Cell) : Cell := (p.2,p.1)
def reflectRowPoint (p : Cell) : Cell := (32-p.1,p.2)

theorem transpose_shape (i j a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (vCells i j a b).image transposePoint = vCells j i b a := by
  ext p
  rcases p with ⟨r,c⟩
  constructor
  · intro hp
    obtain ⟨⟨u,v⟩,hu,eq⟩ := Finset.mem_image.mp hp
    have h := (mem_shape ha hb).mp hu
    simp only [transposePoint,Prod.mk.injEq] at eq
    apply (mem_shape hb ha).mpr
    omega
  · intro hp
    have h := (mem_shape hb ha).mp hp
    refine Finset.mem_image.mpr ⟨(c,r),(mem_shape ha hb).mpr ?_,rfl⟩
    omega

theorem reflectRow_shape (i j a b : Nat) (hi : i+3 ≤ 33)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (vCells i j a b).image reflectRowPoint = vCells (30-i) j (1-a) b := by
  have ha' : 1-a ≤ 1 := by omega
  ext p
  rcases p with ⟨r,c⟩
  constructor
  · intro hp
    obtain ⟨⟨u,v⟩,hu,eq⟩ := Finset.mem_image.mp hp
    have h := (mem_shape ha hb).mp hu
    simp only [reflectRowPoint,Prod.mk.injEq] at eq
    apply (mem_shape ha' hb).mpr
    omega
  · intro hp
    have h := (mem_shape ha' hb).mp hp
    refine Finset.mem_image.mpr ⟨(32-r,c),(mem_shape ha hb).mpr ?_,?_⟩
    · omega
    · apply Prod.ext
      · change 32-(32-r)=r
        omega
      · rfl

def transpose : Reflection where
  point := transposePoint
  inside := by
    rintro ⟨r,c⟩ hp
    have h := mem_board.mp hp
    exact mem_board.mpr ⟨h.2,h.1⟩
  twice := by rintro ⟨r,c⟩ _; rfl
  legal := by
    intro s hs
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hs
    rw [transpose_shape i j a b ha hb]
    exact ⟨j,i,b,a,hj,hi,hb,ha,rfl⟩

def reflectRow : Reflection where
  point := reflectRowPoint
  inside := by
    rintro ⟨r,c⟩ hp
    have h := mem_board.mp hp
    apply mem_board.mpr
    dsimp [reflectRowPoint]
    omega
  twice := by
    rintro ⟨r,c⟩ hp
    have h := mem_board.mp hp
    apply Prod.ext
    · change 32-(32-r)=r
      omega
    · rfl
  legal := by
    intro s hs
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hs
    rw [reflectRow_shape i j a b hi ha hb]
    exact ⟨30-i,j,1-a,b,by omega,hj,by omega,hb,rfl⟩

theorem filtered_holes_card (m : Reflection) {F : Family} (hF : IsPacking 33 F)
    (P : Cell → Prop) [DecidablePred P] :
    ((holes 33 (transform m F)).filter P).card =
      ((holes 33 F).filter (fun p => P (m.point p))).card := by
  have eq : (holes 33 (transform m F)).filter P =
      ((holes 33 F).filter (fun p => P (m.point p))).image m.point := by
    rw [holes_transform m hF]
    ext p
    constructor
    · intro hp
      obtain ⟨hit,yes⟩ := Finset.mem_filter.mp hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hit
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,yes⟩,rfl⟩
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hit,yes⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q,hit,rfl⟩,yes⟩
  rw [eq]
  apply Finset.card_image_of_injOn
  intro p hp q hq same
  exact point_injective m (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1 same

end Packing33Pilot.Symmetry

#check Packing33Pilot.Symmetry.filtered_holes_card

namespace Packing33Pilot.Symmetry
open OMA.S_oeis_a214294 Budget

def transposeCounts (q : Counts) : Counts :=
  ⟨q.nw,q.west,q.sw,q.north,q.center,q.south,q.ne,q.east,q.se⟩

def reflectRowCounts (q : Counts) : Counts :=
  ⟨q.sw,q.south,q.se,q.west,q.center,q.east,q.nw,q.north,q.ne⟩

theorem counts_transpose {F : Family} (hF : IsPacking 33 F) :
    ofHoles (holes 33 (transform transpose F)) = transposeCounts (ofHoles (holes 33 F)) := by
  simp only [ofHoles,transposeCounts,Finset.filter_filter]
  simp only [filtered_holes_card transpose hF]
  simp only [transpose,transposePoint,and_comm]
  congr 1 <;> apply congrArg Finset.card <;> ext p <;>
    simp only [Finset.mem_filter] <;> tauto

theorem counts_reflectRow {F : Family} (hF : IsPacking 33 F) :
    ofHoles (holes 33 (transform reflectRow F)) = reflectRowCounts (ofHoles (holes 33 F)) := by
  have below (r : Nat) : 32-r < 16 ↔ 16 < r := by omega
  have middle (r : Nat) : 32-r = 16 ↔ r = 16 := by omega
  have above (r : Nat) : 16 < 32-r ↔ r < 16 := by omega
  simp only [ofHoles,reflectRowCounts,Finset.filter_filter]
  simp only [filtered_holes_card reflectRow hF]
  simp only [reflectRow,reflectRowPoint,below,middle,above]

/-- Any of the four physical caps can be made the upper cap by a sequence
of exact whole-board isometries, with both packing and hole cardinality preserved. -/
theorem normalize_cap {F : Family} (hF : IsPacking 33 F) (m : Nat)
    (attained : hasCap (ofHoles (holes 33 F)) m) :
    ∃ G : Family, IsPacking 33 G ∧ (holes 33 G).card = (holes 33 F).card ∧
      (ofHoles (holes 33 G)).nw + (ofHoles (holes 33 G)).north +
        (ofHoles (holes 33 G)).ne = m := by
  rcases attained with top | bottom | left | right
  · exact ⟨F,hF,rfl,top⟩
  · refine ⟨transform reflectRow F,transform_packing reflectRow hF,holes_card reflectRow hF,?_⟩
    simpa only [counts_reflectRow hF,reflectRowCounts] using bottom
  · refine ⟨transform transpose F,transform_packing transpose hF,holes_card transpose hF,?_⟩
    simpa only [counts_transpose hF,transposeCounts] using left
  · let T := transform transpose F
    have hT : IsPacking 33 T := transform_packing transpose hF
    refine ⟨transform reflectRow T,transform_packing reflectRow hT,
      (holes_card reflectRow hT).trans (holes_card transpose hF),?_⟩
    simpa only [counts_reflectRow hT,counts_transpose hF,reflectRowCounts,transposeCounts,T] using right

end Packing33Pilot.Symmetry

#check Packing33Pilot.Symmetry.normalize_cap


/-! Packed refinements of the physical minimum-hole half-strip transitions. -/
namespace CapDP.LowerBits
open CapDP.GeometryTransfer CapDP.BitTransfer
open CapDP.LowerTransfer
abbrev LG := CapDP.GeometryTransfer.Group
abbrev LR := Finset Nat

def allowed (s : Seam) (preAfter : LR) (g : LG) : Prop :=
  Compatible ⟨s.first,s.second,preAfter⟩ g
instance (s : Seam) (p : LR) (g : LG) : Decidable (allowed s p g) := by unfold allowed; infer_instance

def newState (s : Seam) (preAfter : LR) (g : LG) : Seam :=
  ⟨s.second ∪ g.middle,preAfter ∪ g.last⟩

def charge (s : Seam) (g : LG) : Nat := (Finset.range 17 \ (s.first ∪ g.first)).card

def physicalEdges (pool : List LG) (preAfter : LR) (s : Seam) : Layer Seam :=
  ((groups pool).filter (allowed s preAfter)).image fun g => (newState s preAfter g,charge s g)

def encodeState (s : Seam) : Carry := ⟨encode s.first,encode s.second⟩

theorem encodeState_inj : Function.Injective encodeState := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have ac : encode a=encode c := congrArg Carry.x eq
  have bd : encode b=encode d := congrArg Carry.y eq
  have eq₁ := encode_injective ac
  have eq₂ := encode_injective bd
  subst c
  subst d
  rfl

def stepBits (s : Carry) (p : Nat) (g : Bits) : Carry :=
  ⟨s.y ||| g.y,p ||| g.z⟩

def costBits (s : Carry) (g : Bits) : Nat :=
  ((Finset.range 17).filter fun r => (s.x ||| g.x).testBit r = false).card

theorem packed_state (s : Seam) (pre : LR) (g : LG) :
    stepBits (encodeState s) (encode pre) (pack g) = encodeState (newState s pre g) := by
  simp only [stepBits,encodeState,pack,newState,encode_or]

theorem packed_cost (s : Seam) (g : LG) : costBits (encodeState s) (pack g) = charge s g := by
  unfold costBits charge
  apply congrArg Finset.card
  ext r
  have bit := bit_encode (s.first ∪ g.first) r
  rw [encode_or] at bit
  change r ∈ (Finset.range 17).filter (fun i => (encode s.first ||| encode g.first).testBit i = false) ↔ _
  simp only [Finset.mem_filter,Finset.mem_sdiff]
  cases h : (encode s.first ||| encode g.first).testBit r <;> simp_all

def packedEdges (pool : List LG) (pre : Nat) (s : Carry) : List (Carry × Nat) :=
  ((enumerate pool).filter fun g => decide (Clear ⟨s.x,s.y,pre⟩ g)).map fun g =>
    (stepBits s pre g,costBits s g)

theorem packedEdges_spec (pool : List LG) (pre : LR) (s : Seam) (p : Carry × Nat) :
    p ∈ packedEdges pool (encode pre) (encodeState s) ↔
      ∃ e ∈ physicalEdges pool pre s, (encodeState e.1,e.2)=p := by
  constructor
  · intro hp
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hp
    obtain ⟨inPool,hclear⟩ := List.mem_filter.mp hb
    obtain ⟨g,hg,rfl⟩ := (enumerate_spec ..).mp inPool
    have fit : allowed s pre g := (pack_clear ⟨s.first,s.second,pre⟩ g).mp (of_decide_eq_true hclear)
    refine ⟨_,Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,fit⟩,rfl⟩,?_⟩
    simpa only [packed_state,packed_cost] using eq
  · rintro ⟨e,he,rfl⟩
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hg
    apply List.mem_map.mpr
    refine ⟨pack g,List.mem_filter.mpr ⟨(enumerate_spec ..).mpr ⟨g,hm,rfl⟩,?_⟩,?_⟩
    · exact decide_eq_true ((pack_clear ⟨s.first,s.second,pre⟩ g).mpr hc)
    · simp only [packed_state,packed_cost]

/-- A faster generator may replace the reference packed enumeration by
establishing this interface for its returned edges. -/
structure Stage where
  pool : List LG
  preAfter : LR
  edges : Carry → List (Carry × Nat)
  exact_edges : ∀ s p, p ∈ edges (encodeState s) ↔
    ∃ e ∈ physicalEdges pool preAfter s, (encodeState e.1,e.2)=p

def referenceStage (pool : List LG) (pre : LR) : Stage :=
  ⟨pool,pre,packedEdges pool (encode pre),packedEdges_spec pool pre⟩

def physicalStage (t : Stage) : Seam → Layer Seam := physicalEdges t.pool t.preAfter

abbrev Costed := Carry × Nat

def Represents (kept : List Costed) (raw : Layer Seam) : Prop :=
  (∀ p ∈ kept, ∃ q ∈ raw, encodeState q.1=p.1 ∧ q.2=p.2) ∧
  (∀ q ∈ raw, ∃ p ∈ kept, encodeState q.1=p.1 ∧ p.2≤q.2)

def expand (stage : Stage) (front : List Costed) : List Costed :=
  front.flatMap fun p => (stage.edges p.1).map fun e => (e.1,p.2+e.2)

theorem expansion_represents (stage : Stage) (front : List Costed) (raw : Layer Seam)
    (valid : Represents front raw) :
    Represents (expand stage front) (extend raw (physicalStage stage)) := by
  constructor
  · intro p hp
    obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    obtain ⟨u,hu,key,cost⟩ := valid.1 s hs
    rw [←key] at he
    obtain ⟨f,hf,eq⟩ := (stage.exact_edges u.1 e).mp he
    exact ⟨(f.1,u.2+f.2),Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨f,hf,rfl⟩⟩,
      congrArg Prod.fst eq,by rw [cost,show f.2=e.2 from congrArg Prod.snd eq]⟩
  · intro p hp
    obtain ⟨u,hu,hm⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨s,hs,key,cost⟩ := valid.2 u hu
    have hit : (encodeState e.1,e.2) ∈ stage.edges s.1 := by
      rw [←key]
      exact (stage.exact_edges _ _).mpr ⟨e,he,rfl⟩
    exact ⟨(encodeState e.1,s.2+e.2),List.mem_flatMap.mpr ⟨s,hs,List.mem_map.mpr ⟨_,hit,rfl⟩⟩,
      rfl,Nat.add_le_add_right cost _⟩

def Compress (kept old : List Costed) : Prop :=
  (∀ z ∈ kept, z ∈ old) ∧ (∀ p ∈ old, ∃ q ∈ kept, q.1=p.1 ∧ q.2≤p.2)

theorem compress_refl (xs : List Costed) : Compress xs xs :=
  ⟨fun _ h => h,fun p h => ⟨p,h,rfl,le_rfl⟩⟩

theorem compress_comp {x y z : List Costed} (a : Compress x y) (b : Compress y z) : Compress x z := by
  constructor
  · exact fun k h => b.1 k (a.1 k h)
  · intro p hp
    obtain ⟨q,hq,qk,qc⟩ := b.2 p hp
    obtain ⟨u,hu,uk,uc⟩ := a.2 q hq
    exact ⟨u,hu,uk.trans qk,uc.trans qc⟩

theorem compress_same {x y : List Costed} (h : ∀ z, z∈x ↔ z∈y) : Compress x y :=
  ⟨fun z => (h z).mp,fun z hz => ⟨z,(h z).mpr hz,rfl,le_rfl⟩⟩

theorem compress_prepend {x y : List Costed} (pre : List Costed) (h : Compress x y) :
    Compress (pre++x) (pre++y) := by
  constructor
  · intro p hp
    exact List.mem_append.mpr ((List.mem_append.mp hp).imp_right (h.1 p))
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨p,List.mem_append.mpr (Or.inl hp),rfl,le_rfl⟩
    · obtain ⟨q,hq,k,c⟩ := h.2 p hp
      exact ⟨q,List.mem_append.mpr (Or.inr hq),k,c⟩

def pushMin (acc : List Costed) (p : Costed) : List Costed :=
  match acc with
  | [] => [p]
  | q::qs => if q.1=p.1 then (if q.2≤p.2 then q::qs else p::qs) else p::q::qs

theorem pushMin_compress (acc : List Costed) (p : Costed) : Compress (pushMin acc p) (p::acc) := by
  cases acc with
  | nil => exact compress_refl _
  | cons q qs =>
    by_cases key : q.1=p.1
    · by_cases cost : q.2≤p.2
      · simp only [pushMin,if_pos key,if_pos cost]
        constructor
        · exact fun _ h => List.mem_cons_of_mem _ h
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨q,List.mem_cons_self,key,cost⟩
          · exact ⟨z,hz,rfl,le_rfl⟩
      · simp only [pushMin,if_pos key,if_neg cost]
        constructor
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨_,List.mem_cons_self,rfl,le_rfl⟩
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact ⟨_,List.mem_cons_self,key.symm,by omega⟩
            · exact ⟨z,List.mem_cons_of_mem _ hz,rfl,le_rfl⟩
    · simp only [pushMin,if_neg key]
      exact compress_refl _

def optimize (xs : List Costed) : List Costed :=
  (xs.mergeSort (fun a b => CapDP.BitFrontier.smaller a.1 b.1)).foldl pushMin []

theorem fold_compress (xs acc : List Costed) : Compress (xs.foldl pushMin acc) (xs++acc) := by
  induction xs generalizing acc with
  | nil => exact compress_refl _
  | cons p ps ih =>
    apply compress_comp (ih (pushMin acc p))
    apply compress_comp (compress_prepend ps (pushMin_compress acc p))
    apply compress_same
    intro z
    simp only [List.mem_append,List.mem_cons]
    tauto

theorem optimized (xs : List Costed) : Compress (optimize xs) xs := by
  apply compress_comp (fold_compress _ [])
  apply compress_same
  intro z
  rw [List.append_nil]
  exact (List.mergeSort_perm ..).mem_iff

theorem represented_after_compression {kept old : List Costed} {raw : Layer Seam}
    (comp : Compress kept old) (valid : Represents old raw) : Represents kept raw := by
  constructor
  · exact fun z h => valid.1 z (comp.1 z h)
  · intro q hq
    obtain ⟨p,hp,k,c⟩ := valid.2 q hq
    obtain ⟨u,hu,uk,uc⟩ := comp.2 p hp
    exact ⟨u,hu,k.trans uk.symm,uc.trans c⟩

def sweep : List Stage → List Costed → List Costed
  | [], front => front
  | s::ss, front => sweep ss (optimize (expand s front))

theorem sweep_represents (stages : List Stage) (front : List Costed) (raw : Layer Seam)
    (valid : Represents front raw) :
    Represents (sweep stages front) (CapDP.LowerTransfer.run false (stages.map physicalStage) raw) := by
  induction stages generalizing front raw with
  | nil => exact valid
  | cons t ts ih =>
    exact ih _ _ (represented_after_compression (optimized _) (expansion_represents t _ _ valid))

def PackedJoin (base : Seam) (l r : Carry) : Prop :=
  (l.x &&& r.y)=encode base.first ∧ (l.y &&& r.x)=encode base.second

theorem packed_join_iff (base l r : Seam) :
    PackedJoin base (encodeState l) (encodeState r) ↔ Joinable base l r := by
  simp only [PackedJoin,encodeState,Joinable,←encode_and,encode_injective.eq_iff]

def missing (a b : Nat) : Nat := ((Finset.range 17).filter (fun r => (a ||| b).testBit r=false)).card

theorem missing_spec (a b : LR) : missing (encode a) (encode b) = (Finset.range 17 \ (a∪b)).card := by
  have h := packed_cost (⟨a,∅⟩ : Seam) (⟨b,∅,∅⟩ : LG)
  exact h

def total (l r : Costed) : Nat := l.2+r.2+missing l.1.x r.1.y+missing l.1.y r.1.x

theorem total_spec (l r : Seam) (a b : Nat) :
    total (encodeState l,a) (encodeState r,b) = joinedCost (Finset.range 17) l r a b := by
  simp only [total,encodeState,missing_spec,joinedCost,newHoles]
  omega

def PackedAccepts (base : Seam) (budget : Nat) (left right : List Costed) : Prop :=
  ∃ l ∈ left, ∃ r ∈ right, PackedJoin base l.1 r.1 ∧ total l r ≤ budget

theorem packed_accepts_iff (base : Seam) (budget : Nat) {left right : List Costed} {ls rs : Layer Seam}
    (hl : Represents left ls) (hr : Represents right rs) :
    PackedAccepts base budget left right ↔ Accepts (Finset.range 17) base budget ls rs := by
  constructor
  · rintro ⟨⟨l,lc⟩,lm,⟨r,rc⟩,rm,join,budgetOk⟩
    obtain ⟨⟨p,pc⟩,hp,lk,cl⟩ := hl.1 _ lm
    obtain ⟨⟨q,qc⟩,hq,rk,cr⟩ := hr.1 _ rm
    change encodeState p=l at lk
    change encodeState q=r at rk
    change pc=lc at cl
    change qc=rc at cr
    subst l
    subst r
    subst lc
    subst rc
    exact ⟨_,hp,_,hq,(packed_join_iff ..).mp join,by simpa only [total_spec] using budgetOk⟩
  · rintro ⟨⟨p,pc⟩,hp,⟨q,qc⟩,hq,join,budgetOk⟩
    obtain ⟨⟨l,lc⟩,lm,lk,cl⟩ := hl.2 _ hp
    obtain ⟨⟨r,rc⟩,rm,rk,cr⟩ := hr.2 _ hq
    change encodeState p=l at lk
    change encodeState q=r at rk
    subst l
    subst r
    refine ⟨_,lm,_,rm,(packed_join_iff ..).mpr join,?_⟩
    rw [total_spec]
    unfold joinedCost at budgetOk ⊢
    change lc≤pc at cl
    change rc≤qc at cr
    omega

end CapDP.LowerBits



/-! Restrict the original family by physical anchor row and half, then use the
same registered column-group machinery in a chart on the residual strip. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerTransfer

def absCol (rev : Bool) (c : Nat) : Nat := if rev then 32-c else c
def absAnchor (rev : Bool) (j : Nat) : Nat := if rev then 30-j else j
def absArm (rev : Bool) (b : Nat) : Nat := if rev then 1-b else b
def world (k : Nat) (rev : Bool) (p : Cell) : Cell := (k+p.1,absCol rev p.2)

theorem absCol_twice (rev : Bool) {c : Nat} (hc : c < 33) :
    absCol rev (absCol rev c) = c := by cases rev <;> simp [absCol] <;> omega

theorem world_inj {k : Nat} {rev : Bool} {p q : Cell}
    (hp : p.2 < 33) (hq : q.2 < 33) (eq : world k rev p = world k rev q) : p = q := by
  obtain ⟨r,c⟩ := p
  obtain ⟨u,d⟩ := q
  have e₁ := congrArg Prod.fst eq
  have e₂ := congrArg Prod.snd eq
  cases rev <;> simp_all [world,absCol,Prod.mk.injEq] <;> omega

theorem shape_image (k : Nat) (rev : Bool) (i j a b : Nat) (hj : j+3 ≤ 33)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    (vCells i j a b).image (world k rev) =
      vCells (k+i) (absAnchor rev j) a (absArm rev b) := by
  have hab : absArm rev b ≤ 1 := by cases rev <;> simp [absArm] <;> omega
  ext p
  obtain ⟨r,c⟩ := p
  constructor
  · intro hp
    obtain ⟨⟨u,v⟩,hit,eq⟩ := Finset.mem_image.mp hp
    have bounds := (mem_shape ha hb).mp hit
    have e₁ := congrArg Prod.fst eq
    have e₂ := congrArg Prod.snd eq
    apply (mem_shape ha hab).mpr
    cases rev <;> simp_all only [world,absCol,absAnchor,absArm,Bool.false_eq_true,
      ↓reduceIte,Prod.fst,Prod.snd] <;> omega
  · intro hp
    have bounds := (mem_shape ha hab).mp hp
    refine Finset.mem_image.mpr ⟨(r-k,absCol rev c),(mem_shape ha hb).mpr ?_,?_⟩
    · cases rev <;> simp_all [absCol,absAnchor,absArm] <;> omega
    · cases rev <;> simp_all [world,absCol,absAnchor,absArm,Prod.mk.injEq] <;> omega

def belongs (F : Family) (k w : Nat) (rev : Bool) (t : Slot) : Prop :=
  k+t.1.val < 31 ∧ t.2.1.val < w ∧ (slotShape t).image (world k rev) ∈ F

instance (F : Family) (k w : Nat) (rev : Bool) (t : Slot) :
    Decidable (belongs F k w rev t) := by unfold belongs; infer_instance

def chart (F : Family) (k w : Nat) (rev : Bool) : Family :=
  ((Finset.univ : Finset Slot).filter (belongs F k w rev)).image slotShape

theorem mem_chart (F : Family) (k w : Nat) (rev : Bool) (s : Tile) :
    s ∈ chart F k w rev ↔ ∃ t : Slot, belongs F k w rev t ∧ slotShape t = s := by
  simp [chart]

theorem chart_tile_image {F : Family} {k w : Nat} {rev : Bool} {s : Tile}
    (hs : s ∈ chart F k w rev) : s.image (world k rev) ∈ F := by
  obtain ⟨t,h,rfl⟩ := (mem_chart ..).mp hs
  exact h.2.2

theorem legal_col {s : Tile} (hs : s ∈ placements 33) {p : Cell} (hp : p ∈ s) : p.2 < 33 := by
  obtain ⟨i,j,a,b,_,hj,ha,hb,rfl⟩ := hs
  obtain ⟨r,c⟩ := p
  have h := (mem_shape ha hb).mp hp
  change c < 33
  omega

theorem chart_legal {F : Family} {k w : Nat} {rev : Bool} {s : Tile}
    (hs : s ∈ chart F k w rev) : s ∈ placements 33 := by
  obtain ⟨t,_,rfl⟩ := (mem_chart ..).mp hs
  exact slot_legal t

theorem mem_image_world {s : Tile} (hs : s ∈ placements 33) {k : Nat} {rev : Bool}
    {p : Cell} (hp : p.2 < 33) : world k rev p ∈ s.image (world k rev) ↔ p ∈ s := by
  constructor
  · intro h
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp h
    exact world_inj (legal_col hs hq) hp eq ▸ hq
  · intro h
    exact Finset.mem_image.mpr ⟨p,h,rfl⟩

theorem chart_packing {F : Family} (valid : IsPacking 33 F) (k w : Nat) (rev : Bool) :
    IsPacking 33 (chart F k w rev) := by
  constructor
  · intro s hs
    exact chart_legal hs
  · intro s hs t ht ne
    have diff : s.image (world k rev) ≠ t.image (world k rev) := by
      intro eq
      apply ne
      ext p
      constructor
      · intro hit
        apply (mem_image_world (k:=k) (rev:=rev) (chart_legal ht) (legal_col (chart_legal hs) hit)).mp
        rw [←eq]
        exact Finset.mem_image.mpr ⟨_,hit,rfl⟩
      · intro hit
        apply (mem_image_world (k:=k) (rev:=rev) (chart_legal hs) (legal_col (chart_legal ht) hit)).mp
        rw [eq]
        exact Finset.mem_image.mpr ⟨_,hit,rfl⟩
    apply Finset.disjoint_left.mpr
    intro p ps pt
    exact Finset.disjoint_left.mp
      (valid.2 (chart_tile_image hs) (chart_tile_image ht) diff)
      (Finset.mem_image.mpr ⟨p,ps,rfl⟩) (Finset.mem_image.mpr ⟨p,pt,rfl⟩)

theorem shape_in_upper {F : Family} {k i j a b : Nat}
    (hi : i < k) (hj : j+3 ≤ 33) (ha : a ≤ 1) (hb : b ≤ 1)
    (hs : vCells i j a b ∈ F) : vCells i j a b ⊆ upperCovered F k := by
  intro p hp
  let v := decide (a=1)
  let z := decide (b=1)
  have bit (n : Nat) (hn : n ≤ 1) : bitValue (decide (n=1)) = n := by
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;> decide
  have eq : stamp j (tile i v z) = vCells i j a b := by
    rw [stamp_tile,bit a ha,bit b hb]
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_range.mpr (by omega),?_⟩
  exact (mem_poolCover ..).mpr ⟨_,legal_tile_in_column k 33 i j v z hi hj,eq.symm ▸ hs,eq.symm ▸ hp⟩

theorem upper_subset (F : Family) (k : Nat) : upperCovered F k ⊆ covered F := by
  intro p hp
  obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨g,_,ht,pt⟩ := (mem_poolCover ..).mp hit
  exact Finset.mem_biUnion.mpr ⟨_,ht,pt⟩

theorem chart_tile {F : Family} {k w i j a b : Nat} {rev : Bool}
    (hi : k+i < 31) (hj : j < 31) (hw : j < w) (ha : a ≤ 1) (hb : b ≤ 1)
    (hF : vCells (k+i) (absAnchor rev j) a (absArm rev b) ∈ F) :
    vCells i j a b ∈ chart F k w rev := by
  let t : Slot := (⟨i,by omega⟩,⟨j,hj⟩,⟨a,by omega⟩,⟨b,by omega⟩)
  apply (mem_chart ..).mpr
  refine ⟨t,⟨hi,hw,?_⟩,rfl⟩
  change (vCells i j a b).image (world k rev) ∈ F
  rwa [shape_image k rev i j a b (by omega) ha hb]

theorem chart_covered_image {F : Family} {k w : Nat} {rev : Bool} {p : Cell}
    (h : p ∈ covered (chart F k w rev)) : world k rev p ∈ covered F := by
  obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨_,chart_tile_image hs,Finset.mem_image.mpr ⟨_,hp,rfl⟩⟩

theorem actual_chart_disjoint {F : Family} (valid : IsPacking 33 F) {k w : Nat}
    {rev : Bool} {r c : Nat} (h : (r,c) ∈ covered (chart F k w rev)) :
    world k rev (r,c) ∉ upperCovered F k := by
  obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp h
  obtain ⟨t,chosen,rfl⟩ := (mem_chart ..).mp hs
  have hi := chosen.1
  have tileF := chosen.2.2
  have origin := shape_image k rev t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val
    (by omega) (by omega) (by omega)
  change (vCells _ _ _ _).image (world k rev) ∈ F at tileF
  rw [origin] at tileF
  have ha : t.2.2.1.val ≤ 1 := by omega
  have hb : absArm rev t.2.2.2.val ≤ 1 := by cases rev <;> simp [absArm] <;> omega
  have disj := lower_tile_disjoint valid ha hb (show k ≤ k+t.1.val by omega) tileF
  apply Finset.disjoint_left.mp disj
  rw [←origin]
  exact Finset.mem_image.mpr ⟨_,hp,rfl⟩

/-- Exact physical partition of a row at or below the cut. The two relative
column coordinates run from opposite outer edges toward the seam. -/
theorem registered_split {F : Family} (valid : IsPacking 33 F) (k r c : Nat) (hc : c < 33) :
    (k+r,c) ∈ covered F ↔ k+r ∈ actualMask F k c ∨
      (r,c) ∈ covered (chart F k 16 false) ∨
      (r,32-c) ∈ covered (chart F k 15 true) := by
  constructor
  · intro hit
    obtain ⟨s,hs,point⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := valid.1 s hs
    by_cases top : i < k
    · exact Or.inl ((mem_actualMask ..).mpr ⟨shape_in_upper top hj ha hb hs point,by omega⟩)
    have roweq : k+(i-k)=i := by omega
    by_cases left : j < 16
    · right
      left
      have chosen : vCells (i-k) j a b ∈ chart F k 16 false := by
        apply chart_tile (by omega) (by omega) left ha hb
        simpa only [absAnchor,absArm,Bool.false_eq_true,↓reduceIte,roweq] using hs
      apply Finset.mem_biUnion.mpr
      refine ⟨_,chosen,(mem_shape ha hb).mpr ?_⟩
      have bds := (mem_shape ha hb).mp point
      omega
    · right
      right
      have hb' : 1-b ≤ 1 := by omega
      have chosen : vCells (i-k) (30-j) a (1-b) ∈ chart F k 15 true := by
        apply chart_tile (by omega) (by omega) (by omega) ha hb'
        simpa only [absAnchor,absArm,↓reduceIte,roweq,show 30-(30-j)=j by omega,
          show 1-(1-b)=b by omega] using hs
      apply Finset.mem_biUnion.mpr
      refine ⟨_,chosen,(mem_shape ha hb').mpr ?_⟩
      have bds := (mem_shape ha hb).mp point
      omega
  · rintro (top | left | right)
    · exact upper_subset F k ((mem_actualMask ..).mp top).1
    · exact chart_covered_image left
    · have h := chart_covered_image right
      simpa only [world,absCol,↓reduceIte,show 32-(32-c)=c by omega] using h

end CapDP.LowerPhysical



/-! A registered residual family takes genuine edges of both minimum-cost
half transfers, with the physical hole ledger in every finalized column. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerTransfer
open CapDP.LowerBits (physicalEdges)

def width (rev : Bool) : Nat := if rev then 15 else 16
abbrev normalized (F : Family) (rev : Bool) := chart F 16 (width rev) rev
abbrev normalizedValid {F : Family} (valid : IsPacking 33 F) (rev : Bool) :=
  chart_packing valid 16 (width rev) rev

def pre (F : Family) (rev : Bool) (c : Nat) : Finset Nat :=
  (Finset.range 17).filter fun r => 16+r ∈ actualMask F 16 (absCol rev c)

def holeRows (F : Family) (rev : Bool) (c : Nat) : Finset Nat :=
  (Finset.range 17).filter fun r => world 16 rev (r,c) ∈ holes 33 F

theorem normalized_columns {F : Family} {rev : Bool} {r c : Nat}
    (h : (r,c) ∈ covered (normalized F rev)) : c < width rev + 2 := by
  obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp h
  obtain ⟨t,chosen,rfl⟩ := (mem_chart ..).mp hs
  have hw := chosen.2.1
  have bd := (mem_shape (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val)
    (b:=t.2.2.2.val) (by omega) (by omega)).mp hp
  omega

theorem normalized_coverage (F : Family) (rev : Bool) :
    upperCovered (normalized F rev) 15 = covered (normalized F rev) := by
  apply Finset.Subset.antisymm (upper_subset _ _)
  intro p hp
  obtain ⟨s,hs,hit⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨t,chosen,rfl⟩ := (mem_chart ..).mp hs
  have hr := chosen.1
  exact shape_in_upper (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val) (b:=t.2.2.2.val)
    (by omega) (by omega) (by omega) (by omega) hs hit

theorem physical_column {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat)
    (hc : c < width rev) : world 16 rev (r,c) ∈ covered F ↔
      16+r ∈ actualMask F 16 (absCol rev c) ∨ (r,c) ∈ covered (normalized F rev) := by
  cases rev
  · have cut := registered_split valid 16 r c (by simpa [width] using lt_trans hc (by decide : 16 < 33))
    have no : (r,32-c) ∉ covered (normalized F true) := by
      intro h
      have lim := normalized_columns h
      simp [width] at lim hc
      omega
    simpa only [world,absCol,Bool.false_eq_true,↓reduceIte,normalized,width,no,or_false] using cut
  · have cc : c < 15 := hc
    have undo : 32-(32-c)=c := by omega
    have cut := registered_split valid 16 r (32-c) (by omega)
    have no : (r,32-c) ∉ covered (normalized F false) := by
      intro h
      have lim := normalized_columns h
      simp [width] at lim
      omega
    simpa only [world,absCol,↓reduceIte,normalized,width,no,false_or,undo] using cut

noncomputable abbrev grp {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :=
  actualGroup (normalizedValid valid rev) 15 c

noncomputable abbrev lag {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c n : Nat) :=
  aged (normalizedValid valid rev) 15 c n

noncomputable def state {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) : Seam :=
  ⟨pre F rev c ∪ ((lag valid rev c 2).last ∪ (lag valid rev c 1).middle),
   pre F rev (c+1) ∪ (lag valid rev c 1).last⟩

theorem lag_zero {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev c 0 = grp valid rev c := by simp [lag,grp,aged]

theorem lag_succ_one {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev (c+1) 1 = grp valid rev c := by simp [lag,grp,aged]

theorem lag_succ_two {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    lag valid rev (c+1) 2 = lag valid rev c 1 := by
  by_cases h : 1 ≤ c
  · simp only [lag,aged,if_pos h,if_pos (show 2 ≤ c+1 by omega),show c+1-2=c-1 by omega]
  · simp only [lag,aged,if_neg h,if_neg (show ¬2 ≤ c+1 by omega)]

theorem grp_in {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) : grp valid rev c ∈ groups (tilesAt 15) := by
  have hw : width rev ≤ 16 := by cases rev <;> decide
  have pick := selected_mem (chosen_selection (normalizedValid valid rev) 15 c)
  simpa only [grp,actualGroup,columnTiles,if_pos (show c+3 ≤ 33 by omega)] using pick

theorem group_avoids_pre {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c d : Nat)
    (hd : d < 3) : Disjoint (pre F rev (c+d)) (lane (grp valid rev c) d) := by
  apply Finset.disjoint_left.mpr
  intro r fixed used
  have hp := (mem_stamp_lane c _ r d hd).mpr used
  rw [actualGroup_stamp] at hp
  obtain ⟨tile,_,chosen,point⟩ := (mem_poolCover ..).mp hp
  have hit : (r,c+d) ∈ covered (normalized F rev) := Finset.mem_biUnion.mpr ⟨_,chosen,point⟩
  exact actual_chart_disjoint valid hit ((mem_actualMask ..).mp (Finset.mem_filter.mp fixed).2).1

theorem registered_allowed {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    LowerBits.allowed (state valid rev c) (pre F rev (c+2)) (grp valid rev c) := by
  have p₀ := group_avoids_pre valid rev c 0 (by decide)
  have p₁ := group_avoids_pre valid rev c 1 (by decide)
  have p₂ := group_avoids_pre valid rev c 2 (by decide)
  change Disjoint (pre F rev c) (grp valid rev c).first at p₀
  change Disjoint (pre F rev (c+1)) (grp valid rev c).middle at p₁
  change Disjoint (pre F rev (c+2)) (grp valid rev c).last at p₂
  have a := actual_fit (normalizedValid valid rev) 15 c
  obtain ⟨d₂,d₁,d₀,_⟩ := a
  refine ⟨?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro r hr hg
    rcases Finset.mem_union.mp hr with fixed | prior
    · exact Finset.disjoint_left.mp p₀ fixed hg
    · rcases Finset.mem_union.mp prior with old | last
      · exact Finset.disjoint_left.mp d₂ old hg
      · exact Finset.disjoint_left.mp d₁ last hg
  · apply Finset.disjoint_left.mpr
    intro r hr hg
    rcases Finset.mem_union.mp hr with fixed | prior
    · exact Finset.disjoint_left.mp p₁ fixed hg
    · exact Finset.disjoint_left.mp d₀ prior hg
  · exact p₂

theorem registered_next {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat) :
    LowerBits.newState (state valid rev c) (pre F rev (c+2)) (grp valid rev c) =
      state valid rev (c+1) := by
  simp [LowerBits.newState,state,lag_succ_one,lag_succ_two,Finset.union_assoc]

theorem registered_charge_rows {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) :
    Finset.range 17 \ ((state valid rev c).first ∪ (grp valid rev c).first) = holeRows F rev c := by
  ext r
  by_cases row : r < 17
  · have hw : width rev ≤ 16 := by cases rev <;> decide
    have ac : absCol rev c < 33 := by cases rev <;> simp [absCol] <;> omega
    have here : world 16 rev (r,c) ∈ board 33 := mem_board.mpr ⟨by change 16+r<33; omega,ac⟩
    have cov := physical_column valid rev r c hc
    have ages := upper_ages (normalizedValid valid rev) 15 c r
    rw [normalized_coverage] at ages
    have zero := lag_zero valid rev c
    change (r,c) ∈ covered (normalized F rev) ↔ r ∈ (lag valid rev c 2).last ∨
      r ∈ (lag valid rev c 1).middle ∨ r ∈ (lag valid rev c 0).first at ages
    rw [zero] at ages
    simp only [Finset.mem_sdiff,Finset.mem_range,row,true_and,Finset.mem_union,state,pre,
      Finset.mem_filter,holeRows,holes,here,Finset.mem_union] at *
    tauto
  · simp [holeRows,row]

theorem registered_edge {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) :
    (state valid rev (c+1),(holeRows F rev c).card) ∈
      physicalEdges (tilesAt 15) (pre F rev (c+2)) (state valid rev c) := by
  apply Finset.mem_image.mpr
  exact ⟨_,Finset.mem_filter.mpr ⟨grp_in valid rev c hc,registered_allowed valid rev c⟩,
    Prod.ext (registered_next valid rev c) (congrArg Finset.card (registered_charge_rows valid rev c hc))⟩

def steps (F : Family) (rev : Bool) : Nat → Nat → List (Seam → Layer Seam)
  | 0,_ => []
  | n+1,c => physicalEdges (tilesAt 15) (pre F rev (c+2)) :: steps F rev n (c+1)

def coreCost (F : Family) (rev : Bool) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,c => (holeRows F rev c).card + coreCost F rev n (c+1)

theorem follow {F : Family} (valid : IsPacking 33 F) (rev : Bool) (n c : Nat)
    (bound : c+n ≤ width rev) (start : Layer Seam) (paid : Nat)
    (hstart : (state valid rev c,paid) ∈ start) :
    (state valid rev (c+n),paid+coreCost F rev n c) ∈
      run false (steps F rev n c) start := by
  induction n generalizing c start paid with
  | zero => simpa [run,steps,coreCost] using hstart
  | succ n ih =>
    have edge := registered_edge valid rev c (by omega)
    have next : (state valid rev (c+1),paid+(holeRows F rev c).card) ∈
        extend start (physicalEdges (tilesAt 15) (pre F rev (c+2))) :=
      Finset.mem_biUnion.mpr ⟨_,hstart,Finset.mem_image.mpr ⟨_,edge,rfl⟩⟩
    have finish := ih (c+1) (by omega) _ _ next
    simpa only [steps,run,Bool.false_eq_true,↓reduceIte,coreCost,Nat.add_assoc,
      show c+1+n=c+(n+1) by omega] using finish

def seed (F : Family) (rev : Bool) : Layer Seam := {(⟨pre F rev 0,pre F rev 1⟩,0)}

theorem registered_half {F : Family} (valid : IsPacking 33 F) (rev : Bool) :
    (state valid rev (width rev),coreCost F rev (width rev) 0) ∈
      run false (steps F rev (width rev) 0) (seed F rev) := by
  have initial : (state valid rev 0,0) ∈ seed F rev := by simp [state,seed,lag,aged,emptyGroup]
  simpa using follow valid rev (width rev) 0 (by omega) (seed F rev) 0 initial

end CapDP.LowerPhysical



/-! The two registered residual endpoints meet in absolute columns 16,17.
Both descriptions of the seam contain precisely the same inherited cells. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.PhysicalProjection CapDP.InterfaceProjection
open CapDP.LowerTransfer

theorem group_stops {F : Family} (valid : IsPacking 33 F) (rev : Bool) {c : Nat}
    (beyond : width rev ≤ c) (d : Nat) (hd : d < 3) (r : Nat) :
    r ∉ lane (grp valid rev c) d := by
  intro hit
  have hs := (mem_stamp_lane c _ r d hd).mpr hit
  rw [actualGroup_stamp] at hs
  obtain ⟨g,legal,hF,_⟩ := (mem_poolCover ..).mp hs
  obtain ⟨i,_,a,b,rfl⟩ := legal_origin legal
  rw [stamp_tile] at hF
  obtain ⟨t,chosen,eq⟩ := (mem_chart ..).mp hF
  have id := anchor_orient_injective (i:=t.1.val) (j:=t.2.1.val) (a:=t.2.2.1.val)
    (b:=t.2.2.2.val) (by omega) (by omega) (bit_le a) (bit_le b) eq
  have bound := chosen.2.1
  omega

theorem covered_by_ages {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r c : Nat) :
    (r,c) ∈ covered (normalized F rev) ↔ r ∈ (lag valid rev c 2).last ∨
      r ∈ (lag valid rev c 1).middle ∨ r ∈ (grp valid rev c).first := by
  have h := upper_ages (normalizedValid valid rev) 15 c r
  rw [normalized_coverage] at h
  change _ ↔ _ ∨ _ ∨ r ∈ (lag valid rev c 0).first at h
  rwa [lag_zero] at h

noncomputable abbrev endpoint {F : Family} (valid : IsPacking 33 F) (rev : Bool) :=
  state valid rev (width rev)

theorem endpoint_first {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r : Nat) :
    r ∈ (endpoint valid rev).first ↔ r ∈ pre F rev (width rev) ∨
      (r,width rev) ∈ covered (normalized F rev) := by
  have h := covered_by_ages valid rev r (width rev)
  have no := group_stops valid rev (le_refl _) 0 (by decide) r
  change r ∉ (grp valid rev (width rev)).first at no
  simp only [endpoint,state,Finset.mem_union]
  tauto

theorem endpoint_second {F : Family} (valid : IsPacking 33 F) (rev : Bool) (r : Nat) :
    r ∈ (endpoint valid rev).second ↔ r ∈ pre F rev (width rev+1) ∨
      (r,width rev+1) ∈ covered (normalized F rev) := by
  have h := covered_by_ages valid rev r (width rev+1)
  rw [lag_succ_two,lag_succ_one] at h
  have z := group_stops valid rev (show width rev ≤ width rev+1 by omega) 0 (by decide) r
  have m := group_stops valid rev (le_refl _) 1 (by decide) r
  change r ∉ (grp valid rev (width rev+1)).first at z
  change r ∉ (grp valid rev (width rev)).middle at m
  simp only [endpoint,state,Finset.mem_union]
  tauto

theorem opposite_disjoint {F : Family} (valid : IsPacking 33 F) {r c : Nat}
    (hc : c < 33) (left : (r,c) ∈ covered (normalized F false))
    (right : (r,32-c) ∈ covered (normalized F true)) : False := by
  obtain ⟨s,hs,ps⟩ := Finset.mem_biUnion.mp left
  obtain ⟨t,ht,pt⟩ := Finset.mem_biUnion.mp right
  obtain ⟨l,hl,rfl⟩ := (mem_chart ..).mp hs
  obtain ⟨u,hu,rfl⟩ := (mem_chart ..).mp ht
  have le := shape_image 16 false l.1.val l.2.1.val l.2.2.1.val l.2.2.2.val
    (by omega) (by omega) (by omega)
  have re := shape_image 16 true u.1.val u.2.1.val u.2.2.1.val u.2.2.2.val
    (by omega) (by omega) (by omega)
  have ne : (slotShape l).image (world 16 false) ≠ (slotShape u).image (world 16 true) := by
    intro eq
    unfold slotShape at eq
    rw [le,re] at eq
    have jl : l.2.1.val < 16 := hl.2.1
    have jr : u.2.1.val < 15 := hu.2.1
    have cols := (anchor_orient_injective (by omega) (by change l.2.2.2.val≤1; omega)
      (by omega) (by change 1-u.2.2.2.val≤1; omega) eq).2.1
    change l.2.1.val=30-u.2.1.val at cols
    omega
  have lp : (16+r,c) ∈ (slotShape l).image (world 16 false) := Finset.mem_image.mpr ⟨_,ps,rfl⟩
  have rp : (16+r,c) ∈ (slotShape u).image (world 16 true) := by
    refine Finset.mem_image.mpr ⟨_,pt,?_⟩
    change (16+r,32-(32-c))=(16+r,c)
    rw [show 32-(32-c)=c by omega]
  exact Finset.disjoint_left.mp (valid.2 hl.2.2 hu.2.2 ne) lp rp

def base (F : Family) : Seam := ⟨pre F false 16,pre F false 17⟩

theorem pre_at (F : Family) (rev : Bool) (r c : Nat) : r ∈ pre F rev c ↔
    r < 17 ∧ 16+r ∈ actualMask F 16 (absCol rev c) := by simp [pre]

theorem right_pre16 (F : Family) : pre F true 16 = pre F false 16 := rfl
theorem right_pre15 (F : Family) : pre F true 15 = pre F false 17 := rfl

theorem seam_join {F : Family} (valid : IsPacking 33 F) :
    Joinable (base F) (endpoint valid false) (endpoint valid true) := by
  constructor
  · ext r
    rw [Finset.mem_inter,endpoint_first,endpoint_second]
    change (r ∈ pre F false 16 ∨ (r,16) ∈ covered (normalized F false)) ∧
      (r ∈ pre F true 16 ∨ (r,16) ∈ covered (normalized F true)) ↔ r ∈ pre F false 16
    rw [right_pre16]
    have disj := @opposite_disjoint F valid r 16 (by decide)
    change ((r,16) ∈ covered (normalized F false) → (r,16) ∈ covered (normalized F true) → False) at disj
    tauto
  · ext r
    rw [Finset.mem_inter,endpoint_second,endpoint_first]
    change (r ∈ pre F false 17 ∨ (r,17) ∈ covered (normalized F false)) ∧
      (r ∈ pre F true 15 ∨ (r,15) ∈ covered (normalized F true)) ↔ r ∈ pre F false 17
    rw [right_pre15]
    have disj := @opposite_disjoint F valid r 17 (by decide)
    change ((r,17) ∈ covered (normalized F false) → (r,15) ∈ covered (normalized F true) → False) at disj
    tauto

theorem seam_missing {F : Family} (valid : IsPacking 33 F) :
    Finset.range 17 \ ((endpoint valid false).first ∪ (endpoint valid true).second) =
      holeRows F false 16 ∧
    Finset.range 17 \ ((endpoint valid false).second ∪ (endpoint valid true).first) =
      holeRows F false 17 := by
  constructor
  · ext r
    by_cases hr : r < 17
    · have hit := registered_split valid 16 r 16 (by decide)
      have on : world 16 false (r,16) ∈ board 33 := mem_board.mpr ⟨by change 16+r<33; omega,by decide⟩
      simp only [Finset.mem_sdiff,Finset.mem_range,hr,true_and,Finset.mem_union,endpoint_first,
        endpoint_second,holeRows,Finset.mem_filter,holes,on,pre_at]
      change ¬((16+r ∈ actualMask F 16 16 ∨ (r,16) ∈ covered (normalized F false)) ∨
        16+r ∈ actualMask F 16 16 ∨ (r,16) ∈ covered (normalized F true)) ↔ (16+r,16) ∉ covered F
      tauto
    · simp [holeRows,hr]
  · ext r
    by_cases hr : r < 17
    · have hit := registered_split valid 16 r 17 (by decide)
      have on : world 16 false (r,17) ∈ board 33 := mem_board.mpr ⟨by change 16+r<33; omega,by decide⟩
      simp only [Finset.mem_sdiff,Finset.mem_range,hr,true_and,Finset.mem_union,endpoint_second,
        endpoint_first,holeRows,Finset.mem_filter,holes,on,pre_at]
      change ¬((16+r ∈ actualMask F 16 17 ∨ (r,17) ∈ covered (normalized F false)) ∨
        16+r ∈ actualMask F 16 17 ∨ (r,15) ∈ covered (normalized F true)) ↔ (16+r,17) ∉ covered F
      tauto
    · simp [holeRows,hr]

theorem seam_missing_card {F : Family} (valid : IsPacking 33 F) :
    newHoles (Finset.range 17) (endpoint valid false) (endpoint valid true) =
      (holeRows F false 16).card + (holeRows F false 17).card := by
  rw [newHoles,(seam_missing valid).1,(seam_missing valid).2]

/-- The numerical result of a finite half checker can be consumed immediately:
the exact original endpoints occur in its raw physical layers, and all of its
minimum-cost states preserve acceptance. -/
theorem registered_acceptance {F : Family} (valid : IsPacking 33 F) (budget : Nat)
    (bound : coreCost F false 16 0 + coreCost F true 15 0 +
      ((holeRows F false 16).card + (holeRows F false 17).card) ≤ budget) :
    Accepts (Finset.range 17) (base F) budget
      (run true (steps F false 16 0) (seed F false))
      (run true (steps F true 15 0) (seed F true)) := by
  apply (accepts_run_iff ..).mpr
  refine ⟨_,registered_half valid false,_,registered_half valid true,seam_join valid,?_⟩
  simpa only [joinedCost,seam_missing_card valid] using bound

end CapDP.LowerPhysical



/-! Count the original lower holes by the two outer sweeps and the seam.
The bridge also records the pointwise implications of a clear middle cross. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot CapDP.LowerTransfer

def lowerHoles (F : Family) : Tile := (holes 33 F).filter (fun p => 16 ≤ p.1)
def columnPoints (F : Family) (c : Nat) : Tile :=
  (holeRows F false c).image (fun r => (16+r,c))

theorem mem_columnPoints (F : Family) (r c j : Nat) :
    (r,j) ∈ columnPoints F c ↔ (r,j) ∈ lowerHoles F ∧ c=j := by
  constructor
  · intro hp
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hp
    have er : 16+u=r := congrArg Prod.fst eq
    have ec : c=j := congrArg Prod.snd eq
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hu
    change (16+u,c) ∈ holes 33 F at h
    exact ⟨Finset.mem_filter.mpr ⟨by simpa only [er,ec] using h,by change 16≤r; omega⟩,ec⟩
  · rintro ⟨hp,ec⟩
    subst c
    obtain ⟨hit,ge⟩ := Finset.mem_filter.mp hp
    have bd := mem_board.mp (Finset.mem_sdiff.mp hit).1
    change 16 ≤ r at ge
    change r < 33 ∧ j < 33 at bd
    have eq : 16+(r-16)=r := by omega
    refine Finset.mem_image.mpr ⟨r-16,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,?_⟩
    · change (16+(r-16),j) ∈ holes 33 F
      rwa [eq]
    · change (16+(r-16),j)=(r,j)
      rw [eq]

theorem lower_columns (F : Family) :
    (Finset.range 33).biUnion (columnPoints F) = lowerHoles F := by
  ext p
  obtain ⟨r,c⟩ := p
  constructor
  · intro h
    obtain ⟨j,_,hit⟩ := Finset.mem_biUnion.mp h
    exact ((mem_columnPoints F r j c).mp hit).1
  · intro h
    have hc := (mem_board.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_range.mpr hc,(mem_columnPoints F r c c).mpr ⟨h,rfl⟩⟩

theorem lower_column_count (F : Family) :
    (lowerHoles F).card = ∑ c ∈ Finset.range 33, (holeRows F false c).card := by
  rw [←lower_columns]
  have dj : ((Finset.range 33 : Finset Nat) : Set Nat).PairwiseDisjoint (columnPoints F) := by
    intro c _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨r,v⟩ x y
    exact ne (((mem_columnPoints F r c v).mp x).2.trans ((mem_columnPoints F r j v).mp y).2.symm)
  rw [Finset.card_biUnion dj]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.card_image_of_injective
  intro r u eq
  have e : 16+r=16+u := congrArg Prod.fst eq
  omega

def countFrom (f : Nat → Nat) (rev : Bool) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,c => f (absCol rev c) + countFrom f rev n (c+1)

theorem holeRows_abs (F : Family) (rev : Bool) (c : Nat) :
    holeRows F rev c = holeRows F false (absCol rev c) := by rfl

theorem cost_absolute (F : Family) (rev : Bool) (n c : Nat) :
    coreCost F rev n c = countFrom (fun j => (holeRows F false j).card) rev n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [coreCost,countFrom,holeRows_abs F rev c,ih]

/-- This 33-term identity depends only on the fixed partition of column IDs. -/
theorem account (f : Nat → Nat) :
    countFrom f false 16 0 + countFrom f true 15 0 + (f 16 + f 17) =
      ∑ c ∈ Finset.range 33, f c := by
  norm_num [countFrom,absCol,Finset.sum_range_succ]
  <;> omega

theorem full_lower_ledger (F : Family) :
    coreCost F false 16 0 + coreCost F true 15 0 +
      ((holeRows F false 16).card + (holeRows F false 17).card) = (lowerHoles F).card := by
  rw [cost_absolute,cost_absolute,lower_column_count]
  exact account _

theorem top_lower_partition (F : Family) :
    ((holes 33 F).filter (fun p => p.1 < 16)).card + (lowerHoles F).card = (holes 33 F).card := by
  let T := (holes 33 F).filter (fun p => p.1 < 16)
  have disj : Disjoint T (lowerHoles F) := by
    apply Finset.disjoint_left.mpr
    intro p a b
    exact (Nat.not_lt_of_ge (Finset.mem_filter.mp b).2) (Finset.mem_filter.mp a).2
  have cover : T ∪ lowerHoles F = holes 33 F := by
    ext p
    simp only [T,lowerHoles,Finset.mem_union,Finset.mem_filter]
    by_cases h : p.1 < 16
    · tauto
    · have h' : 16 ≤ p.1 := by omega
      tauto
  calc
    _ = (T ∪ lowerHoles F).card := (Finset.card_union_of_disjoint disj).symm
    _ = _ := congrArg Finset.card cover

theorem registered_lower_budget {F : Family} (valid : IsPacking 33 F) (budget : Nat)
    (bound : (lowerHoles F).card ≤ budget) :
    Accepts (Finset.range 17) (base F) budget
      (run true (steps F false 16 0) (seed F false))
      (run true (steps F true 15 0) (seed F true)) := by
  apply registered_acceptance valid budget
  rwa [full_lower_ledger]

theorem no_row_zero (F : Family) (rev : Bool) (c : Nat)
    (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) : 0 ∉ holeRows F rev c := by
  intro h
  exact clear _ (Finset.mem_filter.mp h).2 rfl

theorem no_seam_column (F : Family) (clear : ∀ p ∈ holes 33 F, p.2 ≠ 16) :
    holeRows F false 16 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  exact clear _ (Finset.mem_filter.mp hr).2 rfl

theorem q3443_axis_restrictions {F : Family} (valid : IsPacking 33 F)
    (clearRow : ∀ p ∈ holes 33 F, p.1 ≠ 16) (clearCol : ∀ p ∈ holes 33 F, p.2 ≠ 16) :
    Finset.range 17 \ ((endpoint valid false).first ∪ (endpoint valid true).second) = ∅ ∧
    0 ∉ Finset.range 17 \ ((endpoint valid false).second ∪ (endpoint valid true).first) ∧
    ∀ rev c, 0 ∉ holeRows F rev c := by
  rw [(seam_missing valid).1,(seam_missing valid).2,no_seam_column F clearCol]
  exact ⟨rfl,no_row_zero F false 17 clearRow,fun rev c => no_row_zero F rev c clearRow⟩

end CapDP.LowerPhysical



/-! Regional constraints of the q3443 lower geometry and their raw physical
clear-row transfer. All charges here count actual holes of the packing. -/
namespace CapDP.LowerPhysical
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.LowerTransfer

theorem registered_cap_remainder {F : Family} (valid : IsPacking 33 F) (m : Nat)
    (all : (holes 33 F).card = 14) (cap : ((holes 33 F).filter (fun p => p.1 < 16)).card=m) :
    Accepts (Finset.range 17) (base F) (14-m)
      (run true (steps F false 16 0) (seed F false))
      (run true (steps F true 15 0) (seed F true)) := by
  apply registered_lower_budget valid
  have eq := top_lower_partition F
  omega

theorem selected_columns (F : Family) (P : Nat → Prop) [DecidablePred P] :
    ((lowerHoles F).filter (fun p => P p.2)).card =
      ∑ c ∈ Finset.range 33, if P c then (holeRows F false c).card else 0 := by
  let A : Nat → Tile := fun c => if P c then columnPoints F c else ∅
  have sub (c : Nat) : A c ⊆ columnPoints F c := by by_cases h : P c <;> simp [A,h]
  have all : (Finset.range 33).biUnion A = (lowerHoles F).filter (fun p => P p.2) := by
    ext p
    obtain ⟨r,j⟩ := p
    constructor
    · intro h
      obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hh,eq⟩ := (mem_columnPoints F r c j).mp (sub c hc)
      have yes : P c := by by_contra no; simp [A,no] at hc
      exact Finset.mem_filter.mpr ⟨hh,eq ▸ yes⟩
    · intro h
      obtain ⟨hh,yes⟩ := Finset.mem_filter.mp h
      have h33 := (mem_board.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1).2
      apply Finset.mem_biUnion.mpr
      refine ⟨j,Finset.mem_range.mpr h33,?_⟩
      simpa only [A,if_pos yes] using (mem_columnPoints F r j j).mpr ⟨hh,rfl⟩
  have dj : ((Finset.range 33 : Finset Nat) : Set Nat).PairwiseDisjoint A := by
    intro c _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨r,v⟩ x y
    exact ne (((mem_columnPoints F r c v).mp (sub c x)).2.trans
      ((mem_columnPoints F r j v).mp (sub j y)).2.symm)
  rw [←all,Finset.card_biUnion dj]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases yes : P c
  · simp only [A,if_pos yes,columnPoints]
    apply Finset.card_image_of_injective
    intro r u eq
    have e : 16+r=16+u := congrArg Prod.fst eq
    omega
  · simp [A,yes]

theorem cut_ledger (F : Family) :
    coreCost F false 16 0 = ((lowerHoles F).filter (fun p => p.2 < 16)).card ∧
    coreCost F true 15 0 + (holeRows F false 17).card =
      ((lowerHoles F).filter (fun p => 16 < p.2)).card := by
  have left (f : Nat → Nat) : countFrom f false 16 0 =
      ∑ c ∈ Finset.range 33, if c < 16 then f c else 0 := by
    norm_num [countFrom,absCol,Finset.sum_range_succ] <;> omega
  have right (f : Nat → Nat) : countFrom f true 15 0 + f 17 =
      ∑ c ∈ Finset.range 33, if 16 < c then f c else 0 := by
    norm_num [countFrom,absCol,Finset.sum_range_succ] <;> omega
  constructor
  · rw [cost_absolute,selected_columns]
    exact left _
  · rw [cost_absolute,selected_columns]
    exact right _

theorem strict_lower (F : Family) (clearRow : ∀ p ∈ holes 33 F, p.1 ≠ 16) :
    lowerHoles F = (holes 33 F).filter (fun p => 16 < p.1) := by
  ext p
  simp only [lowerHoles,Finset.mem_filter]
  constructor
  · rintro ⟨h,ge⟩
    have ne := clearRow _ h
    exact ⟨h,by omega⟩
  · rintro ⟨h,gt⟩
    exact ⟨h,by omega⟩

def clearEdges (pool : List GeometryTransfer.Group) (after : Finset Nat) (s : Seam) : Layer Seam :=
  ((groups pool).filter fun g => LowerBits.allowed s after g ∧ 0 ∈ s.first ∪ g.first).image
    fun g => (LowerBits.newState s after g,LowerBits.charge s g)

theorem registered_clear_edge {F : Family} (valid : IsPacking 33 F) (rev : Bool) (c : Nat)
    (hc : c < width rev) (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) :
    (state valid rev (c+1),(holeRows F rev c).card) ∈
      clearEdges (tilesAt 15) (pre F rev (c+2)) (state valid rev c) := by
  have must : 0 ∈ (state valid rev c).first ∪ (grp valid rev c).first := by
    by_contra no
    have h := no_row_zero F rev c clear
    rw [←registered_charge_rows valid rev c hc] at h
    exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by decide),no⟩)
  apply Finset.mem_image.mpr
  exact ⟨_,Finset.mem_filter.mpr ⟨grp_in valid rev c hc,registered_allowed valid rev c,must⟩,
    Prod.ext (registered_next valid rev c) (congrArg Finset.card (registered_charge_rows valid rev c hc))⟩

def clearSteps (F : Family) (rev : Bool) : Nat → Nat → List (Seam → Layer Seam)
  | 0,_ => []
  | n+1,c => clearEdges (tilesAt 15) (pre F rev (c+2)) :: clearSteps F rev n (c+1)

theorem clear_follow {F : Family} (valid : IsPacking 33 F) (rev : Bool) (n c : Nat)
    (bound : c+n ≤ width rev) (start : Layer Seam) (paid : Nat)
    (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) (hstart : (state valid rev c,paid) ∈ start) :
    (state valid rev (c+n),paid+coreCost F rev n c) ∈
      run false (clearSteps F rev n c) start := by
  induction n generalizing c start paid with
  | zero => simpa [run,clearSteps,coreCost] using hstart
  | succ n ih =>
    have edge := registered_clear_edge valid rev c (by omega) clear
    have next : (state valid rev (c+1),paid+(holeRows F rev c).card) ∈
        extend start (clearEdges (tilesAt 15) (pre F rev (c+2))) :=
      Finset.mem_biUnion.mpr ⟨_,hstart,Finset.mem_image.mpr ⟨_,edge,rfl⟩⟩
    have finish := ih (c+1) (by omega) _ _ next
    simpa only [clearSteps,run,Bool.false_eq_true,↓reduceIte,coreCost,Nat.add_assoc,
      show c+1+n=c+(n+1) by omega] using finish

theorem registered_clear_half {F : Family} (valid : IsPacking 33 F) (rev : Bool)
    (clear : ∀ p ∈ holes 33 F, p.1 ≠ 16) :
    (endpoint valid rev,coreCost F rev (width rev) 0) ∈
      run false (clearSteps F rev (width rev) 0) (seed F rev) := by
  have initial : (state valid rev 0,0) ∈ seed F rev := by simp [state,seed,lag,PhysicalProjection.aged,emptyGroup]
  simpa using clear_follow valid rev (width rev) 0 (by omega) (seed F rev) 0 clear initial

theorem q3443_lower_pair {F : Family} (valid : IsPacking 33 F)
    (clearRow : ∀ p ∈ holes 33 F, p.1 ≠ 16) (clearCol : ∀ p ∈ holes 33 F, p.2 ≠ 16)
    (west : (((holes 33 F).filter (fun p => 16 < p.1)).filter (fun p => p.2 < 16)).card = 4)
    (east : (((holes 33 F).filter (fun p => 16 < p.1)).filter (fun p => 16 < p.2)).card = 3) :
    ∃ l ∈ run true (clearSteps F false 16 0) (seed F false),
      ∃ r ∈ run true (clearSteps F true 15 0) (seed F true),
        Joinable (base F) l.1 r.1 ∧ l.2 ≤ 4 ∧
        r.2 + (Finset.range 17 \ (l.1.second ∪ r.1.first)).card ≤ 3 ∧
        Finset.range 17 \ (l.1.first ∪ r.1.second) = ∅ ∧
        0 ∉ Finset.range 17 \ (l.1.second ∪ r.1.first) := by
  have cheaper (rev : Bool) := run_covers (clearSteps F rev (width rev) 0)
    (show Covers (seed F rev) (seed F rev) from fun p hp => ⟨p,hp,rfl,le_rfl⟩)
  obtain ⟨l,hl,lk,lc⟩ := cheaper false _ (registered_clear_half valid false clearRow)
  obtain ⟨r,hr,rk,rc⟩ := cheaper true _ (registered_clear_half valid true clearRow)
  change l.1 = endpoint valid false at lk
  change r.1 = endpoint valid true at rk
  change l.2 ≤ coreCost F false 16 0 at lc
  change r.2 ≤ coreCost F true 15 0 at rc
  obtain ⟨w,e⟩ := cut_ledger F
  rw [strict_lower F clearRow,west] at w
  rw [strict_lower F clearRow,east] at e
  obtain ⟨no16,no0,_⟩ := q3443_axis_restrictions valid clearRow clearCol
  refine ⟨l,hl,r,hr,?_,by omega,?_,?_,?_⟩
  · rw [lk,rk]
    exact seam_join valid
  · rw [lk,rk,(seam_missing valid).2]
    omega
  · simpa only [lk,rk] using no16
  · simpa only [lk,rk] using no0

end CapDP.LowerPhysical

