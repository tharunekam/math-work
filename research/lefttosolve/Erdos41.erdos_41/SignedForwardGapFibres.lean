module
prelude
public import MixedShellB3
public import ForwardGapIncidences
public import Init.Data.List.Pairwise
public import Init.ByCases

@[expose] public section
namespace Erdos41.SignedForwardGapFibres
open ForwardGapIncidences ListTripleBridge

def value (r : Incidence) : Int := (r.high:Int)-r.low-r.anchor

def Sites (P : Nat → Prop) (r : Incidence) : Prop :=
  P r.anchor ∧ P r.low ∧ P r.high ∧ r.low<r.high

/-- A reflected original value occurs exactly at the forced edge from that site
to the anchor. This includes the possible original site zero. -/
theorem native {P : Nat → Prop} (B : Unique P) (r : Incidence) (sites : Sites P r)
    (u : Nat) (old : P u) : value r=-(u:Int) ↔ r.anchor=r.high ∧ r.low=u := by
  obtain ⟨ha,hl,hh,lt⟩ := sites
  constructor
  · intro eq
    change (r.high:Int)-r.low-r.anchor=-(u:Int) at eq
    by_cases same : r.high=r.anchor
    · exact ⟨same.symm,by omega⟩
    · have recovered := ProperPairShadow.signed_injective B ha hl old hl hh hl same
        (Nat.ne_of_gt lt)
        (by omega : ((r.anchor+r.low:Nat):Int)-r.high=((u+r.low:Nat):Int)-r.low)
      exact False.elim ((Nat.ne_of_gt lt) recovered.1)
  · rintro ⟨same,low⟩
    dsimp only [value]
    omega

/-- All other signed values have at most two anchor orientations over the whole row,
regardless of the sign, diameter or location of the palette. -/
theorem proper {P : Nat → Prop} (B : Unique P) (events : List Incidence)
    (palette : List Int) (distinct : events.Nodup) (sites : ∀ r∈events,Sites P r)
    (apart : ∀ r∈events,r.high≠r.anchor) (land : ∀ r∈events,value r∈palette) :
    events.length≤2*palette.length := by
  let tag (r : Incidence) := decide (r.anchor≤r.low)
  let code (r : Incidence) := (value r,tag r)
  have inj : (events.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro r s hr hs ne same
    have ev := congrArg Prod.fst same
    have bits := congrArg Prod.snd same
    change (r.high:Int)-r.low-r.anchor=(s.high:Int)-s.low-s.anchor at ev
    obtain ⟨ra,rl,rh,lt⟩ := sites r hr
    obtain ⟨sa,sl,sh,_⟩ := sites s hs
    obtain ⟨a,l,h⟩ := MixedShellCharge.marked B ra rl sa sl rh sh (apart r hr)
      (Nat.ne_of_gt lt)
      (by omega : ((r.anchor+r.low:Nat):Int)-r.high=((s.anchor+s.low:Nat):Int)-s.high)
      bits
    exact ne (by cases r; cases s; simp_all)
  let codes := (palette.map (fun q => (q,false)))++(palette.map (fun q => (q,true)))
  have cover : events.map code ⊆ codes := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    have member := land r hr
    have tagCases : tag r=false ∨ tag r=true := by cases tag r <;> simp
    rcases tagCases with state|state
    · apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨_,member,by simp only [code,state]⟩)
    · apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨_,member,by simp only [code,state]⟩)
  have bound := inj.length_le_of_subset cover
  simp only [codes,List.length_map,List.length_append] at bound
  omega


private theorem split_length {α : Type} (p : α → Bool) (xs : List α) :
    xs.length=(xs.filter p).length+(xs.filter (fun x => !(p x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

/-- Count the forced reflected-site entries separately. Each other palette element
allows at most two incidences, simultaneously across all selected anchors. -/
theorem corrected {P : Nat → Prop} (B : Unique P) (events : List Incidence)
    (palette : List Int) (distinct : events.Nodup) (sites : ∀ r∈events,Sites P r)
    (land : ∀ r∈events,value r∈palette) (isOld : Int → Bool)
    (recognize : ∀ t∈palette,isOld t=true ↔ ∃ u : Nat,P u ∧ t=-(u:Int)) :
    events.length ≤ (events.filter (fun r => decide (r.anchor=r.high))).length+
      2*(palette.filter (fun t => !(isOld t))).length := by
  let forced (r : Incidence) := decide (r.anchor=r.high)
  let others := events.filter (fun r => !(forced r))
  have underlying {r : Incidence} (hr : r∈others) : r∈events ∧ r.high≠r.anchor := by
    obtain ⟨mem,off⟩ := List.mem_filter.mp hr
    refine ⟨mem,?_⟩
    intro same
    have on : forced r=true := decide_eq_true same.symm
    rw [on] at off
    contradiction
  have remaining := proper B others (palette.filter (fun t => !(isOld t)))
    (List.Nodup.sublist List.filter_sublist distinct)
    (fun r hr => sites r (underlying hr).1) (fun r hr => (underlying hr).2) (by
      intro r hr
      obtain ⟨mem,apart⟩ := underlying hr
      have included := land r mem
      apply List.mem_filter.mpr
      refine ⟨included,?_⟩
      cases h : isOld (value r) with
      | false => rfl
      | true =>
        obtain ⟨u,hu,eq⟩ := (recognize _ included).mp h
        exact False.elim (apart ((native B r (sites r mem) u hu).mp eq).1.symm))
  rw [split_length forced events]
  exact Nat.add_le_add_left remaining _

end Erdos41.SignedForwardGapFibres
#print axioms Erdos41.SignedForwardGapFibres.native
#print axioms Erdos41.SignedForwardGapFibres.proper
#print axioms Erdos41.SignedForwardGapFibres.corrected
