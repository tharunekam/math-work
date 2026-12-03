import Sinz35

/-! Sound primitive clauses for the unrestricted 35 by 35 exact-cover model.
The sequential counter follows prior_model.py in lania980's 09:37 release.
This file proves that an at-most-fifteen-hole packing satisfies every valid
primitive clause. An UNSAT certificate is still an explicit assumption. -/

open OMA.S_oeis_a214294 Std.Sat

namespace Packing35

inductive Variable
  | place (t : Slot)
  | hole (p : CellId)
  | counter (p : CellId) (j : Fin 15)
  deriving DecidableEq

def slotCode (t : Slot) : ℕ := (((t.1.val*33+t.2.1.val)*2+t.2.2.1.val)*2+t.2.2.2.val)

/-- Native DIMACS IDs: tiles 1..4356, holes 4357..5581, counters 5582..23956. -/
def varCode : Variable → ℕ
  | .place t => slotCode t+1
  | .hole p => 4357+p.val
  | .counter p j => 5582+p.val*15+j.val

theorem slotCode_lt (t : Slot) : slotCode t < 4356 := by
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
  (axisCandidates 33 u).flatMap fun r => (axisCandidates 33 v).flatMap fun c =>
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
  | carry (p : Fin 1224) (j : Fin 15)
  | step (p : Fin 1224) (j : Fin 14)
  | overflow (p : Fin 1224)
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
  | .overflow p => [(.hole p.succ,false),(.counter p.castSucc 14,false)]

theorem Primitive.physical (q : Primitive) (good : q.valid) {x : Slot → Bool}
    (comp : compatible x) (small : (selectedHoles x).card ≤ 15) :
    q.clause.eval (valuation x)=true := by
  have cap : (encodedHoles x).card ≤ 15 := by rwa [encodedHoles_card]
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
    {x : Slot → Bool} (comp : compatible x) (small : (selectedHoles x).card ≤ 15) :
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

end Packing35
