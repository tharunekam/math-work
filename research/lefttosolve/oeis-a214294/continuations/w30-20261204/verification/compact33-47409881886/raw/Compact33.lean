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
