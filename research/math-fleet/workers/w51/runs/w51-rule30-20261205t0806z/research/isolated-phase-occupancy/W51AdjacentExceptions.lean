import W51JointDrivers
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma

namespace W51.AdjacentExceptions
open W51.AllIsolatedPhases (Hits)
open W51.IsolatedOccupancy (Good split join join_split time_mod)
open W51.JointDrivers (Full FullRows Extra partition)
open W51.ForcedPrefixes (encode decode pad decode_encode)

private def phase {p : Nat} (hp : 0<p) (t : Nat) : Fin p := ⟨t%p,Nat.mod_lt _ hp⟩
private def next {p : Nat} (r : Fin p) : Fin p := phase (by have h:=r.isLt; omega) (r.val+1)
private def word {p : Nat} (hp : 0<p) (z : Fin p → Bool) (t : Nat) := z (phase hp t)

private theorem successor_mod {p : Nat} (hp : 0<p) (t : Nat) :
    phase hp (t+1)=next (phase hp t) := by
  apply Fin.ext
  change (t+1)%p=(t%p+1)%p
  rw [Nat.add_mod t 1 p,Nat.add_mod (t%p) 1 p,Nat.mod_mod]

private theorem next_ne {p : Nat} (hp : 2≤p) (r : Fin p) : next r≠r := by
  intro equal
  have he := congrArg Fin.val equal
  change (r.val+1)%p=r.val at he
  have hr := r.isLt
  by_cases inside : r.val+1<p
  · rw [Nat.mod_eq_of_lt inside] at he; omega
  · rw [show r.val+1=p by omega,Nat.mod_self] at he; omega

private abbrev Row (m p : Nat) := Fin (m*p) → Bool
private abbrev Slot (m : Nat) := Option (Fin m → Bool)

private def tokens {m p : Nat} (hp : 0<p) (z : Fin p → Bool) (a : Row m p) (r : Fin p) : Slot m :=
  if z r then none else some (split (encode (word hp z) (m*p) a) r)

private def recorded {m p : Nat} (data : Fin p → Slot m) (r : Fin p) (i : Fin m) :=
  match data r with
  | none => !(data (next r)).isNone
  | some bits => bits i

private def reconstruct {m p : Nat} (hp : 0<p) (data : Fin p → Slot m) : Row m p :=
  decode (word hp (fun j => (data j).isNone)) (m*p) (join (recorded data))

private theorem flag {m p : Nat} (hp : 0<p) (z : Fin p → Bool) (a : Row m p) (r : Fin p) :
    (tokens hp z a r).isNone=z r := by
  cases h : z r <;> simp [tokens,h]

private def Legal {m p : Nat} (hp : 0<p) (z : Fin p → Bool) (a : Row m p) :=
  ∀ r : Fin p, ∀ i : Fin m, z r=true →
    split (encode (word hp z) (m*p) a) r i ≠ z (next r)

private theorem recovered {m p : Nat} (hp : 0<p) (z : Fin p → Bool) (a : Row m p)
    (legal : Legal hp z a) : reconstruct hp (tokens hp z a)=a := by
  have flags : (fun j => (tokens hp z a j).isNone)=z := funext (flag hp z a)
  have cells : recorded (tokens hp z a)=split (encode (word hp z) (m*p) a) := by
    funext r i
    cases color : z r with
    | false => simp [recorded,tokens,color]
    | true =>
      have tag : tokens hp z a r=none := by simp [tokens,color]
      have notsame := legal r i color
      rw [recorded,tag,flag]
      cases nextBit : z (next r) <;> cases observed : split (encode (word hp z) (m*p) a) r i <;> simp_all
  rw [reconstruct,flags,cells,join_split,decode_encode]

private abbrev Key {p : Nat} (r : Fin p) := {j : Fin p // j≠r ∧ j≠next r}
private abbrev Ticket (m p : Nat) := Σ r : Fin p, Key r → Slot m

private def expand {m p : Nat} (ticket : Ticket m p) (j : Fin p) : Slot m :=
  if hj : j≠ticket.1 ∧ j≠next ticket.1 then ticket.2 ⟨j,hj⟩ else none

private theorem marked {m p : Nat} (hp : 0<p) (z : Fin p → Bool) (a : Row m p)
    (legal : Legal hp z a) (r : Fin p) (first : z r=true) (second : z (next r)=true) :
    ∃ ticket : Ticket m p, reconstruct hp (expand ticket)=a := by
  let data := tokens hp z a
  let ticket : Ticket m p := ⟨r,fun j => data j.val⟩
  have same : expand ticket=data := by
    funext j
    by_cases hj : j≠r ∧ j≠next r
    · simp only [expand,ticket,dif_pos hj]
    · have eq : j=r ∨ j=next r := by tauto
      rcases eq with one | two
      · subst j; simp [expand,ticket,data,tokens,first]
      · subst j; simp [expand,ticket,data,tokens,second]
  exact ⟨ticket,by rw [same]; exact recovered hp z a legal⟩

private theorem capture {m p : Nat} (hp : 0<p) (a : Good m p)
    (failed : ¬Full p (m*p) (pad a.val)) :
    ∃ ticket : Ticket m p, reconstruct hp (expand ticket)=a.val := by
  classical
  have witness : ∃ w : Nat → Bool, (∀ t,w (t+p)=w t) ∧
      (∃ t,w t=true) ∧ ¬Hits w (pad a.val) (m*p) := by
    by_contra absent
    apply failed
    intro w period nonempty
    by_contra nohit
    exact absent ⟨w,period,nonempty,nohit⟩
  obtain ⟨w,period,nonempty,nohit⟩ := witness
  have clock (t : Nat) : w t=w (t%p) := by
    have multiple (i k : Nat) : w (i+p*k)=w i := by
      induction k with
      | zero => rw [Nat.mul_zero,Nat.add_zero]
      | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,period,ih]
    simpa only [Nat.mod_add_div] using multiple (t%p) (t/p)
  let z (r : Fin p) := w r.val
  have wordeq : word hp z=w := by funext t; exact (clock t).symm
  have both : ∃ t, w t=true ∧ w (t+1)=true := by
    by_contra absent
    apply nohit
    apply a.property w period nonempty
    intro t on
    cases h : w (t+1) with
    | false => rfl
    | true => exact False.elim (absent ⟨t,on,h⟩)
  obtain ⟨t,black,after⟩ := both
  let r := phase hp t
  have on : z r=true := (clock t).symm.trans black
  have neighbor : z (next r)=true := by
    change z (next (phase hp t))=true
    rw [←successor_mod]
    exact (clock (t+1)).symm.trans after
  apply marked hp z a.val _ r on neighbor
  intro b i live equal
  let u : Fin (m*p) := finProdFinEquiv (i,b)
  have atPhase : phase hp u.val=b := Fin.ext (time_mod b i)
  have wd : w u.val=z b := by rw [←wordeq]; exact congrArg z atPhase
  have succPhase : w (u.val+1)=z (next b) := by
    rw [←wordeq]
    change z (phase hp (u.val+1))=z (next b)
    rw [successor_mod,atPhase]
  apply nohit
  refine ⟨u.val,u.isLt,wd.trans live,?_⟩
  change encode w (m*p) a.val u=w (u.val+1)
  rw [succPhase,←wordeq]
  exact equal

private theorem key_count {p : Nat} (hp : 2≤p) (r : Fin p) :
    Fintype.card (Key r)=p-2 := by
  classical
  let omit : Finset (Fin p) := {r,next r}
  have represent : ∀ j : Fin p,j∈omitᶜ ↔ j≠r ∧ j≠next r := by intro j; simp [omit,not_or]
  rw [Fintype.card_of_subtype omitᶜ represent,Finset.card_compl]
  simp [omit,Ne.symm (next_ne hp r)]

private theorem ticket_count (m p : Nat) (hp : 2≤p) :
    Nat.card (Ticket m p)=p*(2^m+1)^(p-2) := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_bool,Fintype.card_fin,key_count hp,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem extra_bound (m p : Nat) (hp : 2≤p) : Nat.card (Extra m p)≤p*(2^m+1)^(p-2) := by
  classical
  let pos : 0<p := by omega
  let pick (a : Extra m p) := Classical.choose (capture pos a.val a.property)
  have repr (a : Extra m p) : reconstruct pos (expand (pick a))=a.val.val :=
    Classical.choose_spec (capture pos a.val a.property)
  have inj : Function.Injective pick := by
    intro a b same
    apply Subtype.ext
    apply Subtype.ext
    rw [←repr a,←repr b,same]
  exact (Nat.card_le_card_of_injective pick inj).trans (le_of_eq (ticket_count m p hp))

theorem all_driver_bounds (m p : Nat) (hp : 2≤p) :
    (2^m-1)^p-p*(2^m+1)^(p-2)≤Nat.card (FullRows m p) ∧
    Nat.card (FullRows m p)≤(2^m-1)^p := by
  have total := partition m p hp
  have extra := extra_bound m p hp
  omega

#print axioms extra_bound
#print axioms all_driver_bounds
end W51.AdjacentExceptions
