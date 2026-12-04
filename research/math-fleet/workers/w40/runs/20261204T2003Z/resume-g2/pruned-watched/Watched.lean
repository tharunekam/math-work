import MaskPropagation
import SignedDPLL

namespace W40Watched

-- A fixed-depth persistent radix tree avoids linear-size array copies on rollback.
inductive Slots (α : Type) where
  | empty
  | value (x : α)
  | fork (left right : Slots α)
  deriving Inhabited

def Slots.get (fallback : α) : Nat → Nat → Slots α → α
  | _, _, .value x => x
  | n+1, k, .fork l r => if k % 2 = 0 then get fallback n (k/2) l else get fallback n (k/2) r
  | _, _, _ => fallback

def Slots.put : Nat → Nat → α → Slots α → Slots α
  | 0, _, x, _ => .value x
  | n+1, k, x, tree =>
    let (l,r) := match tree with | .fork a b => (a,b) | _ => (.empty,.empty)
    if k % 2 = 0 then .fork (put n (k/2) x l) r else .fork l (put n (k/2) x r)

structure State where
  blocked : Nat := 0
  pending : List Nat := []
  buckets : Slots (List Nat) := .empty
  pairs : Slots (Nat × Nat) := .empty

-- 12 bits cover 2082 literal indices, 16 bits cover the 35750 clause identifiers.
private def link (s : State) (lit cid : Nat) : State :=
  {s with buckets := s.buckets.put 12 lit (cid :: s.buckets.get [] 12 lit) }

private def pair (s : State) (cid a b : Nat) : State :=
  {s with pairs := s.pairs.put 16 cid (a,b)}

def assign (s : State) (k : Nat) (b : Bool) : State :=
  let i := 2*(k-1) + if b then 0 else 1
  {s with blocked := W40Mask.assign s.blocked (k-1) b, pending := i :: s.pending}

private def applyUnit (c : Nat) (s : State) : Option State := do
  let m ← W40Mask.step c s.blocked
  return if m = s.blocked then s else
    {s with blocked := m, pending := (m ^^^ s.blocked).log2 :: s.pending}

private def seedClause (db : Nat → Option Nat) (s : State) (cid : Nat) : Option State :=
  match db cid with
  | none => some s
  | some c =>
    let a := c.log2
    let rest := c ^^^ (2 ^ a)
    if c = 0 || rest = 0 then applyUnit c s
    else
      let b := rest.log2
      some (link (link (pair s cid a b) a cid) b cid)

def seed (db : Nat → Option Nat) : Nat → Nat → State → Option State
  | 0, _, s => some s
  | n+1, i, s => (seedClause db s i).bind (seed db n (i+1))

-- All watcher choices are untrusted hints. A conflict or new false bit can
-- arise only through applyUnit on an actual clause retrieved from db.
private def moveOrUnit (c other cid rest : Nat) (s : State) : Option State :=
  if rest = 0 then applyUnit c s
  else some (link (pair s cid other rest.log2) rest.log2 cid)

private def examine (db : Nat → Option Nat) (cid other : Nat) (s : State) : Option State :=
  if s.blocked.testBit (W40Mask.opposite other) then some s else
  match db cid with
  | none => some s
  | some c =>
    let r := W40Mask.residual c s.blocked
    let rest := if r.testBit other then r ^^^ (2^other) else r
    moveOrUnit c other cid rest s

private def touched (db : Nat → Option Nat) (lit cid : Nat) (s : State) : Option State :=
  let (a,b) := s.pairs.get (0,0) 16 cid
  if lit != a && lit != b then some s else examine db cid (if a = lit then b else a) s

private def drain (db : Nat → Option Nat) (lit : Nat) : List Nat → State → Option State
  | [], s => some s
  | i :: is, s => (touched db lit i s).bind (drain db lit is)

def close (db : Nat → Option Nat) : Nat → State → Option State
  | 0, s => some s
  | n+1,s =>
    match s.pending with
    | [] => some s
    | lit :: todo =>
      let ids := s.buckets.get [] 12 lit
      let cleared := {s with pending := todo, buckets := s.buckets.put 12 lit []}
      (drain db lit ids cleared).bind (close db n)

def DbSat (v : Nat → Bool) (db : Nat → Option Nat) : Prop :=
  ∀ i c, db i = some c → W40Mask.ClauseSat v c

private theorem unit_sound {v : Nat → Bool} {c : Nat} {s : State}
    (hc : W40Mask.ClauseSat v c) (hs : W40Mask.Fits v s.blocked) :
    ∃ t, applyUnit c s = some t ∧ W40Mask.Fits v t.blocked := by
  obtain ⟨m, hm, hf⟩ := W40Mask.step_sound hc hs
  by_cases he : m = s.blocked
  · exact ⟨s, by simp [applyUnit, hm, he], hs⟩
  · exact ⟨{s with blocked := m, pending := (m ^^^ s.blocked).log2 :: s.pending},
      by simp [applyUnit, hm, he], hf⟩

private theorem seedClause_sound {v db s} (hf : DbSat v db) (hs : W40Mask.Fits v s.blocked) (i) :
    ∃ t, seedClause db s i = some t ∧ W40Mask.Fits v t.blocked := by
  cases h : db i with
  | none => exact ⟨s, by simp [seedClause, h], hs⟩
  | some c =>
    simp only [seedClause,h]
    split
    · exact unit_sound (hf i c h) hs
    · exact ⟨_, rfl, hs⟩

theorem seed_sound {v db} (hf : DbSat v db) (n i s) (hs : W40Mask.Fits v s.blocked) :
    ∃ t, seed db n i s = some t ∧ W40Mask.Fits v t.blocked := by
  induction n generalizing i s with
  | zero => exact ⟨s, rfl, hs⟩
  | succ n ih =>
    obtain ⟨t, ht, hm⟩ := seedClause_sound hf hs i
    obtain ⟨u, hu, hmu⟩ := ih (i+1) t hm
    exact ⟨u, by simp [seed, ht, hu], hmu⟩

private theorem move_sound {v c} (other i rest s) (hf : W40Mask.ClauseSat v c)
    (hs : W40Mask.Fits v s.blocked) :
    ∃ t, moveOrUnit c other i rest s = some t ∧ W40Mask.Fits v t.blocked := by
  unfold moveOrUnit
  split
  · exact unit_sound hf hs
  · exact ⟨_,rfl,hs⟩

private theorem examine_sound {v db} (hf : DbSat v db) (i other s) (hs : W40Mask.Fits v s.blocked) :
    ∃ t, examine db i other s = some t ∧ W40Mask.Fits v t.blocked := by
  unfold examine
  split
  · exact ⟨s,rfl,hs⟩
  · cases h : db i with
    | none => exact ⟨s,rfl,hs⟩
    | some c => exact move_sound _ _ _ s (hf i c h) hs

private theorem touched_sound {v db} (hf : DbSat v db) (lit i s) (hs : W40Mask.Fits v s.blocked) :
    ∃ t, touched db lit i s = some t ∧ W40Mask.Fits v t.blocked := by
  unfold touched
  cases h : s.pairs.get (0,0) 16 i with
  | mk a b =>
    dsimp only
    split
    · exact ⟨s,rfl,hs⟩
    · exact examine_sound hf _ _ s hs

private theorem drain_sound {v db} (hf : DbSat v db) (lit ids s) (hs : W40Mask.Fits v s.blocked) :
    ∃ t, drain db lit ids s = some t ∧ W40Mask.Fits v t.blocked := by
  induction ids generalizing s with
  | nil => exact ⟨s,rfl,hs⟩
  | cons i is ih =>
    obtain ⟨t,ht,hm⟩ := touched_sound hf lit i s hs
    obtain ⟨u,hu,hmu⟩ := ih t hm
    exact ⟨u,by simp [drain,ht,hu],hmu⟩

theorem close_sound {v db} (hf : DbSat v db) (n s) (hs : W40Mask.Fits v s.blocked) :
    ∃ t, close db n s = some t ∧ W40Mask.Fits v t.blocked := by
  induction n generalizing s with
  | zero => exact ⟨s,rfl,hs⟩
  | succ n ih =>
    cases hp : s.pending with
    | nil => exact ⟨s,by simp [close,hp],hs⟩
    | cons lit todo =>
      let ids := s.buckets.get [] 12 lit
      let cleared := {s with pending := todo, buckets := s.buckets.put 12 lit []}
      obtain ⟨t,ht,hm⟩ := drain_sound hf lit ids cleared hs
      obtain ⟨u,hu,hmu⟩ := ih t hm
      refine ⟨u, ?_, hmu⟩
      simp only [close,hp]
      change (drain db lit ids cleared).bind (close db n) = some u
      rw [ht]
      exact hu

def run {C : Type} (db : Nat → Option Nat) (count rounds fuel : Nat)
    (next : Nat → C → Option (Nat × C)) (cursor : C) : Bool :=
  ((seed db count 0 {}).bind (W40SignedDPLL.check next assign (close db rounds) fuel 0 cursor)).isSome

theorem run_sound {C : Type} (db : Nat → Option Nat) (count rounds fuel : Nat)
    (next : Nat → C → Option (Nat × C)) (cursor : C)
    (accepted : run db count rounds fuel next cursor = true) : ¬ ∃ v, DbSat v db := by
  rintro ⟨v,hv⟩
  obtain ⟨s,hi,hs⟩ := seed_sound hv count 0 {} (W40Mask.empty_fits v)
  cases hr : W40SignedDPLL.check next assign (close db rounds) fuel 0 cursor s with
  | none => simp [run,hi,hr] at accepted
  | some t =>
    exact W40SignedDPLL.check_sound next assign (close db rounds) (fun k => v (k-1)) (fun u => W40Mask.Fits v u.blocked)
      (fun _ _ _ h he => W40Mask.assign_sound h he)
      (fun u h => close_sound hv rounds u h) fuel 0 cursor s t hr hs

end W40Watched
