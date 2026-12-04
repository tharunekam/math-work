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


/-! A cut tree may choose any board cell in its target mask. This supports
lifted masks outside the nine-by-nine region of the older corner decoder. -/
namespace Packing33Pilot
open Std.Sat Rup

abbrev PointTree := Nat → CellId × Nat

def pointChoices (p : CellId) (placed : List Slot) : List Slot :=
  (slotsAt p).filter fun t => !(placed.any fun s => localConflict s t)

theorem pointChoices_mem {x : Slot → Bool} (comp : compatible x) {placed : List Slot}
    (hs : ∀ s∈placed, x s=true) {p : CellId} (covered : pointOf p ∉ selectedHoles x) :
    ∃ t ∈ pointChoices p placed, x t=true := by
  obtain ⟨t,ht,on⟩ := localChoices_mem comp hs covered 0
  unfold localChoices at ht
  exact ⟨t,(List.mergeSort_perm ..).mem_iff.mp ht,on⟩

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

namespace Packing33Pilot
private def target3 : List CellId := [957,959,991,993,1023,1024,1025,1027,1056,1057,1059]
private def nodes3 : Array (Nat × Nat) := #[(1056,1),(1024,4),(1024,5),(1023,8),(1057,9),(957,9),(957,10),(991,11),(991,12),(1025,12),(1059,13),(959,14),(993,14),(1027,14),(993,16),(959,16),(993,17)]
private def tree3 : PointTree := fun i =>
  let row := (nodes3[i]?).getD (0,0)
  (cellOfCode row.1,row.2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem pointCutControl3 : pointCheck target3 tree3 7 0 [] = true := by
  decide +kernel

private def target30 : List CellId := [759,760,761,792,794,795,799,827,830,831,858,859,860,863,866,891,892,894,898,928,957,958,961,962,990,992,993,996,1024,1027,1028,1030,1056,1057,1059,1062]
private def nodes30 : Array (Nat × Nat) := #[(1056,1),(1024,4),(1024,5),(1024,8),(1057,9),(957,9),(957,10),(1059,11),(990,12),(992,13),(1059,15),(1027,16),(891,17),(1059,20),(1059,21),(1027,21),(992,23),(892,25),(1059,26),(858,29),(1027,30),(992,30),(992,30),(957,31),(957,31),(859,32),(1027,32),(1027,33),(993,36),(859,36),(993,36),(958,36),(961,36),(1028,37),(1062,38),(1062,39),(962,40),(996,40),(1030,40),(1030,42),(996,43),(996,43),(961,45),(962,47),(962,47),(962,50),(962,51),(928,51),(928,51),(859,53),(792,56),(894,60),(894,60),(792,63),(792,64),(894,65),(760,66),(859,70),(759,72),(859,73),(859,73),(859,73),(792,74),(760,77),(894,78),(827,79),(827,81),(859,85),(794,87),(859,88),(827,89),(827,89),(760,91),(827,91),(760,91),(827,95),(759,97),(860,98),(760,99),(792,101),(792,101),(794,102),(859,103),(859,103),(859,103),(794,103),(827,103),(859,104),(761,104),(760,106),(795,107),(794,109),(794,110),(794,111),(794,111),(760,112),(795,113),(760,115),(827,115),(827,115),(794,116),(760,116),(860,116),(794,116),(794,116),(794,117),(761,117),(760,117),(760,117),(827,118),(827,118),(761,118),(761,118),(760,118),(760,118),(794,119),(863,119),(761,122),(761,122),(831,122),(898,124),(830,125),(898,126),(898,127),(866,127),(831,129),(866,129),(831,129),(831,129),(799,130)]
private def tree30 : PointTree := fun i =>
  let row := (nodes30[i]?).getD (0,0)
  (cellOfCode row.1,row.2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem pointCutControl30 : pointCheck target30 tree30 20 0 [] = true := by
  decide +kernel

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

namespace Packing33Pilot.Rup.Watched

private def fromRows (arr : Array Clause) (i : Nat) : Clause := (arr[i]?).getD []

private def db213590 := fromRows #[
  [(3599,false),(3723,false)],
  [(3599,false),(3724,false)],
  [(3721,true),(3723,true),(3724,true),(4901,true)],
  [(3599,false),(3721,true),(4901,true)]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem watched213590 : verifiedStep db213590 3 4901 = true := by
  decide +kernel

private def deniedControl := fromRows #[[(3599,false),(3723,false)],[(3599,false),(3724,false)],[(3721,true),(3723,true),(3724,true),(4901,true)],[(3599,true)],[(3721,false)],[(4901,false)],[]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem watchedTerminalControl : verifyFrom deniedControl 4901 1 6 (prefixState deniedControl 6 4901) = true := by
  decide +kernel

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
theorem watched209395 : verifiedStep db209395 16 993 = true := by
  decide +kernel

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
theorem watched213735 : verifiedStep db213735 64 7930 = true := by
  decide +kernel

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
theorem watched234602 : verifiedStep db234602 128 7203 = true := by
  decide +kernel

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

namespace Packing33Pilot.P00.Capsule
private def bytesControl := #["AwEIAMwBAST3BQEBHwIBBBwDARsBAQMDGQECBB4dAQMBHAIBAxwDAQIaAQIDggEU4AFc3AFcIVRUYliZAWJdzwFiIp0BmQFQ4gFKHRlZFFQLXd0BGgsaFVZeY2MXG58B","XxubAZYBF9cBVxcTkwHLAYMCEdEBQ0NRgQKLAUALC0vDAUFRhwGHAosBREsHhwEBB4EChwFATIEBA0NECwsLBEcLggFBhQFERAREQYUBAQdHBAEMBEQEAgFBBwcCAgFB","BM0BAgKJAVJIUhKOAQkOCUkGAgOeOPUBuBIA"]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem decodeLiftedCutControl : metrics bytesControl = some (1,1,2,130) := by
  decide +kernel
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
  have nz : slotCode s + 1 ≠ 0 := by omega
  have ub : slotCode s + 1 ≤ 3844 := by omega
  simp [varCode,dimacsValue,nz,ub,slot_decode]

theorem dimacs_hole (x : Slot → Bool) (p : CellId) :
    dimacsValue x (varCode (.hole p)) = decide (pointOf p ∈ selectedHoles x) := by
  have nz : 3845 + p.val ≠ 0 := by omega
  have low : ¬ 3845 + p.val ≤ 3844 := by omega
  have high : 3845 + p.val ≤ 4933 := by omega
  have decode : cellOfCode p.val = p := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt p.isLt
  simp [varCode,dimacsValue,nz,low,high,decode]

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
    ([(regionalHole q i,false),(regionalRow q i,true)] : Rup.Clause).eval
      (dimacsValue x) = true := by
  have row := regional_counter_value x q i 0 hi (cap_pos q)
  have hole := regional_hole_value x q i hi
  by_cases h : regionPoint q i ∈ selectedHoles x
  · have member : i ∈ regionHoles x q := by simp [regionHoles,hi,h]
    have next := counter_seed (regionHoles x q) i member
    simpa [CNF.Clause.eval,hole,Nat.add_zero,h] using row.trans (by simp [next])
  · simp [CNF.Clause.eval,hole,h]

theorem regional_carry (x : Slot → Bool) (q : Fin 4) (i j : Nat)
    (hi : 0 < i) (hi' : i < 256) (hj : j < cap q) :
    ([(regionalRow q i-cap q+j,false),(regionalRow q i+j,true)] : Rup.Clause).eval
      (dimacsValue x) = true := by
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
    ([(regionalHole q i,false),(regionalRow q i-cap q+j,false),
        (regionalRow q i+j+1,true)] : Rup.Clause).eval (dimacsValue x) = true := by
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
    ([(regionalHole q i,false),(regionalRow q i-1,false)] : Rup.Clause).eval
      (dimacsValue x) = true := by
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
    ([(3845+p.val,false)] : Rup.Clause).eval (dimacsValue x) = true := by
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
    ([(3845+p.val, decide (pointOf p=(2,3) ∨ pointOf p=(3,0) ∨
      pointOf p=(30,29) ∨ pointOf p=(29,32)))] : Rup.Clause).eval (dimacsValue x) = true := by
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
