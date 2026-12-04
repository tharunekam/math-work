import MaskPropagation
import SignedDPLL

namespace W40Occurrences

structure State where
  blocked : Nat := 0
  pending : List Nat := []

def DbSat (v : Nat → Bool) (db : Nat → Option Nat) : Prop :=
  ∀ i c, db i = some c → W40Mask.ClauseSat v c

def assign (s : State) (k : Nat) (b : Bool) : State :=
  let i := 2*(k-1) + if b then 0 else 1
  ⟨W40Mask.assign s.blocked (k-1) b, i :: s.pending⟩

/-- An index hit is a hint to inspect an actual clause. The kernel checks the
residual clause before every new false literal or conflict. -/
def touch (db : Nat → Option Nat) (cid : Nat) (s : State) : Option State :=
  match db cid with
  | none => some s
  | some c => do
    let m ← W40Mask.step c s.blocked
    if m = s.blocked then return s
    else return ⟨m, (m ^^^ s.blocked).log2 :: s.pending⟩

def scan (db : Nat → Option Nat) : List Nat → State → Option State
  | [], s => some s
  | i :: is, s => (touch db i s).bind (scan db is)

def close (db : Nat → Option Nat) (hits : Nat → List Nat) : Nat → State → Option State
  | 0, s => some s
  | n+1, s =>
    match s.pending with
    | [] => some s
    | i :: rest => (scan db (hits i) ⟨s.blocked,rest⟩).bind (close db hits n)

theorem touch_sound {v db} (hf : DbSat v db) (i s) (hs : W40Mask.Fits v s.blocked) :
    ∃ t, touch db i s = some t ∧ W40Mask.Fits v t.blocked := by
  cases h : db i with
  | none => exact ⟨s, by simp [touch,h], hs⟩
  | some c =>
    obtain ⟨m,hm,hf'⟩ := W40Mask.step_sound (hf i c h) hs
    by_cases he : m = s.blocked
    · exact ⟨s,by simp [touch,h,hm,he],hs⟩
    · exact ⟨⟨m, (m ^^^ s.blocked).log2 :: s.pending⟩,by simp [touch,h,hm,he],hf'⟩

theorem scan_sound {v db} (hf : DbSat v db) (ids s) (hs : W40Mask.Fits v s.blocked) :
    ∃ t, scan db ids s = some t ∧ W40Mask.Fits v t.blocked := by
  induction ids generalizing s with
  | nil => exact ⟨s,rfl,hs⟩
  | cons i is ih =>
    obtain ⟨t,ht,hmt⟩ := touch_sound hf i s hs
    obtain ⟨u,hu,hmu⟩ := ih t hmt
    exact ⟨u,by simp [scan,ht,hu],hmu⟩

theorem close_sound {v db} (hf : DbSat v db) (hits n s) (hs : W40Mask.Fits v s.blocked) :
    ∃ t, close db hits n s = some t ∧ W40Mask.Fits v t.blocked := by
  induction n generalizing s with
  | zero => exact ⟨s,rfl,hs⟩
  | succ n ih =>
    cases hp : s.pending with
    | nil => exact ⟨s,by simp [close,hp],hs⟩
    | cons i rest =>
      obtain ⟨t,ht,hmt⟩ := scan_sound hf (hits i) ⟨s.blocked,rest⟩ hs
      obtain ⟨u,hu,hmu⟩ := ih t hmt
      exact ⟨u,by simp [close,hp,ht,hu],hmu⟩

def run {C : Type} (db : Nat → Option Nat) (units : List Nat) (hits : Nat → List Nat)
    (rounds fuel : Nat) (next : Nat → C → Option (Nat × C)) (cursor : C) : Bool :=
  ((scan db units {}).bind (W40SignedDPLL.check next assign (close db hits rounds) fuel 0 cursor)).isSome

theorem run_sound {C : Type} (db : Nat → Option Nat) (units : List Nat) (hits : Nat → List Nat)
    (rounds fuel : Nat) (next : Nat → C → Option (Nat × C)) (cursor : C)
    (h : run db units hits rounds fuel next cursor = true) : ¬ ∃ v, DbSat v db := by
  rintro ⟨v,hv⟩
  obtain ⟨s,hi,hs⟩ := scan_sound hv units {} (W40Mask.empty_fits v)
  cases hr : W40SignedDPLL.check next assign (close db hits rounds) fuel 0 cursor s with
  | none => simp [run,hi,hr] at h
  | some t =>
    exact W40SignedDPLL.check_sound next assign (close db hits rounds) (fun k => v (k-1))
      (fun s => W40Mask.Fits v s.blocked) (fun _ _ _ h he => W40Mask.assign_sound h he)
      (fun u hm => close_sound hv hits rounds u hm) fuel 0 cursor s t hr hs
end W40Occurrences

#print axioms W40Occurrences.run_sound
