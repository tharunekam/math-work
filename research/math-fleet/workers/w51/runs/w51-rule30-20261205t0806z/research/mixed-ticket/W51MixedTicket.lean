import W51JointDrivers
import W51MixedObservations
import Mathlib.Data.Fintype.Sigma

namespace W51.MixedTicket
open W51.AllIsolatedPhases (off Hits)
open W51.IsolatedOccupancy (Good split join split_join join_split time_mod criterion)
open W51.JointDrivers (Extra Full FullRows partition)
open W51.ForcedPrefixes (encode pad)
open W51.MixedObservations (Protocol observation bijective)
open W51.ForcedHalf (simulate)

private abbrev Row (m p : Nat) := Fin (m*p) → Bool
private abbrev Column (m : Nat) := Fin m → Bool
private def phase {p : Nat} (hp : 0<p) (t : Nat) : Fin p := ⟨t%p,Nat.mod_lt _ hp⟩
def next {p : Nat} (r : Fin p) : Fin p :=
  phase (by have h := r.isLt; omega) (r.val+1)
private def word {p : Nat} (hp : 0<p) (z : Fin p → Bool) (t : Nat) := z (phase hp t)

private theorem successor_mod {p : Nat} (hp : 0<p) (t : Nat) :
    phase hp (t+1)=next (phase hp t) := by
  apply Fin.ext
  change (t+1)%p=(t%p+1)%p
  rw [Nat.add_mod t 1 p,Nat.add_mod (t%p) 1 p,Nat.mod_mod]

private def selectDrive {m p : Nat} (hp : 0<p) (z : Fin p → Bool) : Protocol (m*p) :=
  fun t _ => if word hp z t.val then word hp z else off

/-- The all-black autonomous column serves as the flag for an active driver
phase. An isolated-clearing row never needs this column for an inactive phase. -/
private def table {m p : Nat} (z : Fin p → Bool) (a : Row m p) (r : Fin p) : Column m :=
  if z r then fun _ => true else split (encode off (m*p) a) r

private noncomputable def flag {m p : Nat} (table : Fin p → Column m) (r : Fin p) : Bool := by
  classical
  exact decide (table r=fun _ => true)

private theorem flag_table {m p : Nat} (hp : 2≤p) (z : Fin p → Bool) (a : Good m p) :
    flag (table z a.val)=z := by
  funext r
  have nonconstant := (criterion m p hp a.val).mp a.property r
  cases bit : z r <;> simp [flag,table,bit,nonconstant]

private noncomputable def symbols {m p : Nat} (data : Fin p → Column m) (r : Fin p) (i : Fin m) :
    Bool := if flag data r then !(flag data (next r)) else data r i

def NoHit {m p : Nat} (hp : 0<p) (z : Fin p → Bool) (a : Row m p) :=
  ¬ Hits (word hp z) (pad a) (m*p)

private theorem reads {m p : Nat} (hp : 2≤p) (pos : 0<p) (z : Fin p → Bool)
    (a : Good m p) (safe : NoHit pos z a.val) :
    split (observation (selectDrive pos z) a.val)=symbols (table z a.val) := by
  funext r i
  let u : Fin (m*p) := finProdFinEquiv (i,r)
  have here : phase pos u.val=r := Fin.ext (time_mod r i)
  have live : word pos z u.val=z r := congrArg z here
  have later : word pos z (u.val+1)=z (next r) := by
    change z (phase pos (u.val+1))=z (next r)
    rw [successor_mod,here]
  change simulate (if word pos z u.val then word pos z else off) (pad a.val) u.val 0=
    (if flag (table z a.val) r then !(flag (table z a.val) (next r)) else table z a.val r i)
  rw [flag_table hp z a,live]
  cases bit : z r with
  | false => simp only [Bool.false_eq_true,if_false,table,bit] <;> rfl
  | true =>
    simp only [if_true]
    have gap : simulate (word pos z) (pad a.val) u.val 0≠z (next r) :=
      fun eq => safe ⟨u.val,u.isLt,live.trans bit,eq.trans later.symm⟩
    cases atHead : simulate (word pos z) (pad a.val) u.val 0 <;>
      cases after : z (next r) <;> simp_all

private abbrev Other {p : Nat} (r : Fin p) := {j : Fin p // j≠r ∧ j≠next r}
private abbrev Ticket (m p : Nat) := Σ r : Fin p, Other r → Column m

private def expand {m p : Nat} (ticket : Ticket m p) (j : Fin p) : Column m :=
  if h : j≠ticket.1 ∧ j≠next ticket.1 then ticket.2 ⟨j,h⟩ else fun _ => true

private def Drives {m p : Nat} (pos : 0<p) (a : Good m p) (ticket : Ticket m p) :=
  ∃ z : Fin p → Bool, NoHit pos z a.val ∧ expand ticket=table z a.val

private theorem recover {m p : Nat} (hp : 2≤p) (pos : 0<p) (a b : Good m p) (t : Ticket m p)
    (ca : Drives pos a t) (cb : Drives pos b t) : a=b := by
  obtain ⟨z,za,ta⟩ := ca
  obtain ⟨w,wb,tb⟩ := cb
  have eq : table z a.val=table w b.val := ta.symm.trans tb
  have zw : z=w := (flag_table hp z a).symm.trans
    ((congrArg flag eq).trans (flag_table hp w b))
  subst w
  apply Subtype.ext
  apply (bijective (selectDrive pos z) (fun _ _ _ _ => rfl)).1
  have rows := (reads hp pos z a za).trans ((congrArg symbols eq).trans (reads hp pos z b wb).symm)
  exact (join_split _).symm.trans ((congrArg join rows).trans (join_split _))
private theorem admissible {m p : Nat} (pos : 0<p) (a : Extra m p) :
    ∃ t : Ticket m p, Drives pos a.val t := by
  classical
  have witness : ∃ w : Nat → Bool, (∀ t,w (t+p)=w t) ∧
      (∃ t,w t=true) ∧ ¬Hits w (pad a.val.val) (m*p) := by
    by_contra absent
    apply a.property
    intro w period black
    by_contra missed
    exact absent ⟨w,period,black,missed⟩
  obtain ⟨w,period,nonempty,nohit⟩ := witness
  have clock (t : Nat) : w t=w (t%p) := by
    have multiple (i k : Nat) : w (i+p*k)=w i := by
      induction k with
      | zero => rw [Nat.mul_zero,Nat.add_zero]
      | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,period,ih]
    simpa only [Nat.mod_add_div] using multiple (t%p) (t/p)
  let z (r : Fin p) := w r.val
  have wordeq : word pos z=w := funext (fun t => (clock t).symm)
  have adjacent : ∃ t, w t=true ∧ w (t+1)=true := by
    by_contra absent
    apply nohit
    apply a.val.property w period nonempty
    intro t on
    cases h : w (t+1) with
    | false => rfl
    | true => exact False.elim (absent ⟨t,on,h⟩)
  obtain ⟨t,first,second⟩ := adjacent
  let r := phase pos t
  have black : z r=true := (clock t).symm.trans first
  have nextBlack : z (next r)=true := by
    change z (next (phase pos t))=true
    rw [←successor_mod]
    exact (clock (t+1)).symm.trans second
  let data := table z a.val.val
  let ticket : Ticket m p := ⟨r,fun j => data j.val⟩
  refine ⟨ticket,z,?_,?_⟩
  · change ¬Hits (word pos z) (pad a.val.val) (m*p)
    simpa only [wordeq] using nohit
  · funext j
    by_cases h : j≠r ∧ j≠next r
    · simp only [expand,ticket,dif_pos h,data]
    · have which : j=r ∨ j=next r := by tauto
      rcases which with eq | eq
      · subst j; simp [expand,ticket,table,black]
      · subst j; simp [expand,ticket,table,nextBlack]

private theorem next_ne {p : Nat} (hp : 2≤p) (r : Fin p) : next r≠r := by
  intro equal
  have he := congrArg Fin.val equal
  change (r.val+1)%p=r.val at he
  have hr := r.isLt
  by_cases inside : r.val+1<p
  · rw [Nat.mod_eq_of_lt inside] at he; omega
  · rw [show r.val+1=p by omega,Nat.mod_self] at he; omega

private theorem key_count {p : Nat} (hp : 2≤p) (r : Fin p) :
    Fintype.card (Other r)=p-2 := by
  classical
  let omit : Finset (Fin p) := {r,next r}
  have represent : ∀ j : Fin p,j∈omitᶜ ↔ j≠r ∧ j≠next r := by intro j; simp [omit,not_or]
  rw [Fintype.card_of_subtype omitᶜ represent,Finset.card_compl]
  simp [omit,Ne.symm (next_ne hp r)]

private theorem card_ticket (m p : Nat) (hp : 2≤p) :
    Nat.card (Ticket m p)=p*(2^m)^(p-2) := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,key_count hp,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Every row that clears the isolated periodic experiments but misses a
nonzero periodic word has one of p windows with two omitted phase columns.
All the remaining columns use the ordinary m-bit alphabet. -/
theorem extra_bound (m p : Nat) (hp : 2≤p) :
    Nat.card (Extra m p)≤p*(2^m)^(p-2) := by
  classical
  let pos : 0<p := by omega
  let pick (a : Extra m p) := Classical.choose (admissible pos a)
  have injective : Function.Injective pick := by
    intro a b same
    have ca : Drives pos a.val (pick a) := Classical.choose_spec (admissible pos a)
    have cb : Drives pos b.val (pick b) := Classical.choose_spec (admissible pos b)
    rw [same] at ca
    exact Subtype.ext (recover hp pos a.val b.val (pick b) ca cb)
  exact (Nat.card_le_card_of_injective pick injective).trans (le_of_eq (card_ticket m p hp))

/-- These are m-bit column tables with two cyclically adjacent all-black
columns. The other columns are arbitrary. Distinct exceptional physical
rows have distinct full tables even when both have several adjacent pairs. -/
abbrev AdjacentTable (m p : Nat) :=
  {data : Fin p → (Fin m → Bool) //
    ∃ r : Fin p, data r=(fun _ => true) ∧ data (next r)=(fun _ => true)}

theorem cyclic_table_bound (m p : Nat) (hp : 2≤p) :
    Nat.card (Extra m p)≤Nat.card (AdjacentTable m p) := by
  classical
  let pos : 0<p := by omega
  let pick (a : Extra m p) := Classical.choose (admissible pos a)
  have certified (a : Extra m p) : Drives pos a.val (pick a) :=
    Classical.choose_spec (admissible pos a)
  have pair (t : Ticket m p) : ∃ r : Fin p,
      expand t r=(fun _ => true) ∧ expand t (next r)=(fun _ => true) :=
    ⟨t.1,by simp [expand],by simp [expand]⟩
  let assign (a : Extra m p) : AdjacentTable m p := ⟨expand (pick a),pair (pick a)⟩
  apply Nat.card_le_card_of_injective assign
  intro a b equal
  have same : expand (pick a)=expand (pick b) := congrArg Subtype.val equal
  obtain ⟨z,safe,ct⟩ := certified b
  exact Subtype.ext (recover hp pos a.val b.val (pick a) (certified a) ⟨z,safe,same.trans ct⟩)

/-- Count the actual missed words with multiplicity, retaining the initial
row in each pair. The black phases are encoded by exactly the marker columns. -/
abbrev MissedPair (m p : Nat) (pos : 0<p) :=
  {a : Good m p × (Fin p → Bool) // (∃ r, a.2 r=true) ∧ NoHit pos a.2 a.1.val}

theorem missed_pairs_bound (m p : Nat) (hp : 2≤p) (pos : 0<p) :
    Nat.card (MissedPair m p pos)≤Nat.card (AdjacentTable m p) := by
  classical
  have flagged (v : MissedPair m p pos) : ∃ r : Fin p,
      table v.val.2 v.val.1.val r=(fun _ => true) ∧
      table v.val.2 v.val.1.val (next r)=(fun _ => true) := by
    let w := word pos v.val.2
    have period (t : Nat) : w (t+p)=w t := by
      apply congrArg v.val.2
      apply Fin.ext
      exact Nat.add_mod_right t p
    have nonempty : ∃ t,w t=true := by
      obtain ⟨r,on⟩ := v.property.1
      have rd : phase pos r.val=r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
      exact ⟨r.val,(congrArg v.val.2 rd).trans on⟩
    have adjacent : ∃ t,w t=true ∧ w (t+1)=true := by
      by_contra none
      apply v.property.2
      apply v.val.1.property w period nonempty
      intro t on
      cases bit : w (t+1) with
      | false => rfl
      | true => exact False.elim (none ⟨t,on,bit⟩)
    obtain ⟨t,on,after⟩ := adjacent
    let r := phase pos t
    have first : v.val.2 r=true := on
    have second : v.val.2 (next r)=true := by
      change v.val.2 (next (phase pos t))=true
      rw [←successor_mod]
      exact after
    exact ⟨r,by simp [table,first],by simp [table,second]⟩
  let pack (v : MissedPair m p pos) : AdjacentTable m p :=
    ⟨table v.val.2 v.val.1.val,flagged v⟩
  apply Nat.card_le_card_of_injective pack
  intro a b same
  have eq : table a.val.2 a.val.1.val=table b.val.2 b.val.1.val := congrArg Subtype.val same
  have words : a.val.2=b.val.2 :=
    (flag_table hp _ _).symm.trans ((congrArg flag eq).trans (flag_table hp _ _))
  have ca := reads hp pos a.val.2 a.val.1 a.property.2
  have cb := reads hp pos b.val.2 b.val.1 b.property.2
  rw [words] at ca
  have cells := ca.trans ((congrArg symbols (show table b.val.2 a.val.1.val=table b.val.2 b.val.1.val by simpa only [words] using eq)).trans cb.symm)
  have init : a.val.1.val=b.val.1.val :=
    (bijective (selectDrive pos b.val.2) (fun _ _ _ _ => rfl)).1
      ((join_split _).symm.trans ((congrArg join cells).trans (join_split _)))
  exact Subtype.ext (Prod.ext (Subtype.ext init) words)

/-- The isolated-word density differs from the full joint density by at
most p/4^m for every period and every finite window. -/
theorem full_bound (m p : Nat) (hp : 2≤p) :
    (2^m-1)^p≤Nat.card (FullRows m p)+p*(2^m)^(p-2) ∧
    Nat.card (FullRows m p)≤(2^m-1)^p := by
  have split := partition m p hp
  have bound := extra_bound m p hp
  omega

end W51.MixedTicket
#print axioms W51.MixedTicket.extra_bound
#print axioms W51.MixedTicket.full_bound
#print axioms W51.MixedTicket.cyclic_table_bound
#print axioms W51.MixedTicket.missed_pairs_bound
