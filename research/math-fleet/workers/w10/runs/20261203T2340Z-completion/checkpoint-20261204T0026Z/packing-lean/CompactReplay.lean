import Integration

open Std.Sat
namespace Packing35
open Rup

def cornerPoint (mode pos : ℕ) : CellId :=
  let r := pos/9
  let c := pos%9
  let r := if mode/2%2=1 then 34-r else r
  let c := if mode%2=1 then 34-c else c
  cellOfCode (35*r+c)

def localSlotKey (mode : ℕ) (t : Slot) : ℕ :=
  let r := if mode/2%2=1 then 32-t.1.val else t.1.val
  let c := if mode%2=1 then 32-t.2.1.val else t.2.1.val
  let a := if mode/2%2=1 then 1-t.2.2.1.val else t.2.2.1.val
  let b := if mode%2=1 then 1-t.2.2.2.val else t.2.2.2.val
  ((r*33+c)*2+a)*2+b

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

end Packing35


open Std.Sat
namespace Packing35.Rup

structure PhysicalRule where
  clause : CNF.Clause Variable
  sound : ∀ x, compatible x → (selectedHoles x).card ≤ 15 → clause.eval (valuation x)=true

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
    exact varCode_inj.extend_apply (valuation x) _ w
  apply impossible steps last positive v
  intro i hi
  rw [ruleDatabase,if_pos hi,CNF.Clause.eval_relabel,lift]
  exact (rules i).sound x comp small

end Packing35.Rup

namespace Packing35.Rup
private def mask0 : List Nat := [0,2,5,6,8,9,10,11,14,15,17,20,25,27,29,32,35,36,37,38,42,47,54,56,64]
private def tree0 : Table := (.fork (.fork (.fork (.fork (.page 11 0x1582e8a49b814e2505080) (.page 14 0x8252a92aa3998c80011008e2a0)) (.fork (.page 13 0xbc400bee6c036b20561aa1d38f) (.page 0 0))) (.fork (.fork (.page 12 0xfa4e2501dd9dd06c8eb1b025) (.page 5 17)) (.fork (.page 13 0xf0cf680041caa01c70e3755a99) (.page 0 0)))) (.fork (.fork (.fork (.page 12 0xa1401488501481b01b725682) (.page 14 0x8e808002002a9e640199a66620)) (.fork (.page 13 0xd10010325e02f007803f141808) (.page 0 0))) (.fork (.fork (.page 13 0x12cc9a45f1b6802803c01e01d) (.page 0 0)) (.fork (.page 14 0x8822188842000800aa0990065f0f) (.page 0 0)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem hit0m0 : localCheck 0 (mask0.map (cornerPoint 0)) tree0 16 0 [] = true := by decide +kernel


set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem hit0m3 : localCheck 3 (mask0.map (cornerPoint 3)) tree0 16 0 [] = true := by decide +kernel


private def physicalInput (n : Nat) : PhysicalRule :=
  if n%8=7 then
    match n/8 with
    | 0 => cutRule 0 (mask0.map (cornerPoint 0)) tree0 16 0 hit0m0
    | _ => tagRule 0
  else tagRule n
private def inputCodes : Table := (.packed 6 0x2179b6154d1000 0x1f59d0001)
private def learned : Table := (.packed 9 0x1e29ac098e9d351105c00 0x3188314fc3044dccc8f034f484c44dc84c85313600333b70a6270000a4a75414c4e0001fe5bd7800053aaca6268000a98982000288000a988c2230004)
private def proofHints : Table := (.fork (.page 0 0) (.page 21 0xf8000fc0007e0003f0001f8000fc0007e0003f0001))

private def denseTags (i : Nat) := physicalInput (inputCodes.get i)
private def denseDb := ruleDatabase denseTags 8 learned
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem range8to16 : scan (validStep denseDb proofHints) 8 8 = true := by decide +kernel

end Packing35.Rup

#print axioms Packing35.Rup.disproof_of_rules
#print axioms Packing35.Rup.hit0m0
#print axioms Packing35.Rup.hit0m3
#print axioms Packing35.Rup.range8to16
