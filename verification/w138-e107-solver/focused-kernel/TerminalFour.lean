prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Array.Lemmas
import Init.Data.List.Erase
import Init.Omega

namespace W138Parallel
abbrev Satisfied (p : Nat → Prop) (c : List Nat) := ∃ v ∈ c, p v
def mask : Nat := 2^4-1
def rd (s v : Nat) := (s >>> (4*v)) &&& mask
def add (s v bits : Nat) := if bits = 0 then s else s ||| ((bits &&& mask) <<< (4*v))
def Safe (p : Nat → Prop) (k s : Nat) := ∀ v, (rd s v).testBit k = true → ¬p v

theorem safeAdd {p : Nat → Prop} {k v bits s : Nat}
    (hs : Safe p k s) (hb : bits.testBit k = true → ¬p v) : Safe p k (add s v bits) := by
  by_cases hz : bits = 0
  · simpa only [add, if_pos hz] using hs
  intro x hx
  simp only [rd, add, if_neg hz, mask, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true_iff,
    Bool.or_eq_true_iff, decide_eq_true_eq] at hx
  rcases hx with ⟨hold | ⟨hlo,hb',hhi⟩, hk⟩
  · apply hs x
    simp only [rd, mask, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, Bool.and_eq_true_iff, decide_eq_true_eq]
    exact ⟨hold,hk⟩
  · have h : v=x := by omega
    subst x
    apply hb
    simpa only [Nat.add_sub_cancel_left] using hb'

def meet (s : Nat) : List Nat → Nat → Nat
  | [], h => h
  | v::vs, h => meet s vs (h &&& rd s v)

theorem meetBit (s : Nat) (c : List Nat) (h k : Nat) :
    (meet s c h).testBit k = true ↔
      h.testBit k = true ∧ ∀ v ∈ c, (rd s v).testBit k = true := by
  induction c generalizing h with
  | nil => simp [meet]
  | cons v c ih =>
    rw [meet, ih, Nat.testBit_and]
    simp [and_assoc]

def seedRow (bit : Nat) : List Nat → Nat → Nat
  | [], s => s
  | v::c, s => seedRow bit c (add s v (2^bit))

theorem seedRowSafe {p : Nat → Prop} {k bit : Nat} (c : List Nat) (s : Nat)
    (hs : Safe p k s) (h : bit = k → ∀ v ∈ c, ¬p v) : Safe p k (seedRow bit c s) := by
  induction c generalizing s with
  | nil => exact hs
  | cons v c ih =>
    apply ih (add s v (2^bit))
    · apply safeAdd hs
      intro hb
      have eq : bit = k := by simpa [Nat.testBit_two_pow] using hb
      exact h eq v (by simp)
    · intro e x hx
      exact h e x (by simp [hx])

def seedAll (db : Nat → List Nat) (a : Nat) : List Nat → Nat → Nat
  | [], s => s
  | q::qs, s => seedAll db a qs (seedRow q (db (a+q)) s)

theorem seedAllSafe {p : Nat → Prop} {k a : Nat} (db : Nat → List Nat) (qs : List Nat)
    (s : Nat) (hs : Safe p k s) (hn : ¬Satisfied p (db (a+k))) :
    Safe p k (seedAll db a qs s) := by
  induction qs generalizing s with
  | nil => exact hs
  | cons q qs ih =>
    apply ih
    apply seedRowSafe _ _ hs
    intro eq v hv hp
    subst q
    exact hn ⟨v,hv,hp⟩

def propagate (opp : Nat → Nat) (old : Nat) (c : List Nat) (allowed : Nat) :
    List Nat → Nat → Nat
  | [], acc => acc
  | v::vs, acc =>
    propagate opp old c allowed vs (add acc (opp v) (meet old (c.erase v) allowed))

theorem propagateSafe {p : Nat → Prop} {opp : Nat → Nat} (hop : ∀ v, p v → ¬p (opp v))
    {k gate : Nat} {old : Nat} (hc : Safe p k old) (c vs : List Nat) (acc : Nat)
    (ha : Safe p k acc) (hrow : gate.testBit k = true → Satisfied p c) :
    Safe p k (propagate opp old c gate vs acc) := by
  induction vs generalizing acc with
  | nil => exact ha
  | cons v vs ih =>
    apply ih
    apply safeAdd ha
    intro h
    obtain ⟨hg, hall⟩ := (meetBit old (c.erase v) gate k).mp h
    obtain ⟨x,hx,hp⟩ := hrow hg
    by_cases e : x = v
    · subst x
      exact hop v hp
    · have hx' : x ∈ c.erase v := (List.mem_erase_of_ne e).mpr hx
      exact False.elim (hc x (hall x hx') hp)

abbrev State := Nat × Nat
def StateSafe (p : Nat → Prop) (k : Nat) (s : State) :=
  Safe p k s.1 ∧ s.2.testBit k = false

def step (db : Nat → List Nat) (opp : Nat → Nat) (a n j : Nat) (s : State) : State :=
  let gate := (2^n - 1) <<< (j+1-a)
  let c := db j
  (propagate opp s.1 c gate c s.1, s.2 ||| meet s.1 c gate)

theorem stepSafe {p : Nat → Prop} {db : Nat → List Nat} {opp : Nat → Nat}
    {k a n j : Nat} {s : State} (hop : ∀ v, p v → ¬p (opp v))
    (earlier : ∀ z < a+k, Satisfied p (db z)) (hs : StateSafe p k s) :
    StateSafe p k (step db opp a n j s) := by
  let gate := (2^n - 1) <<< (j+1-a)
  have hrow (hg : gate.testBit k = true) : Satisfied p (db j) := by
    change (((2^n - 1) <<< (j+1-a)).testBit k) = true at hg
    rw [Nat.testBit_shiftLeft] at hg
    have h : j+1-a ≤ k := of_decide_eq_true (Bool.and_eq_true_iff.mp hg).1
    exact earlier j (by omega)
  constructor
  · exact propagateSafe hop hs.1 _ _ _ hs.1 hrow
  · change (s.2 ||| meet s.1 (db j) gate).testBit k = false
    rw [Nat.testBit_or, hs.2]
    simp only [Bool.false_or]
    cases h : (meet s.1 (db j) gate).testBit k with
    | false => rfl
    | true =>
      obtain ⟨hg,hm⟩ := (meetBit s.1 (db j) gate k).mp h
      obtain ⟨v,hv,hp⟩ := hrow hg
      exact False.elim (hs.1 v (hm v hv) hp)

def pass (db : Nat → List Nat) (opp : Nat → Nat) (a n : Nat) :
    List Nat → State → State
  | [], s => s
  | j::js, s => pass db opp a n js (step db opp a n j s)

theorem passSafe {p : Nat → Prop} {db : Nat → List Nat} {opp : Nat → Nat}
    {k a n : Nat} (pool : List Nat) (s : State) (hop : ∀ v, p v → ¬p (opp v))
    (earlier : ∀ z < a+k, Satisfied p (db z)) (hs : StateSafe p k s) :
    StateSafe p k (pass db opp a n pool s) := by
  induction pool generalizing s with
  | nil => exact hs
  | cons j js ih => exact ih _ (stepSafe hop earlier hs)

def rounds (db : Nat → List Nat) (opp : Nat → Nat) (a n : Nat) (pool : List Nat) :
    Nat → State → State
  | 0, s => s
  | r+1, s => if s.2 &&& (2^n-1) = 2^n-1 then s
               else rounds db opp a n pool r (pass db opp a n pool s)

theorem roundsSafe {p : Nat → Prop} {db : Nat → List Nat} {opp : Nat → Nat}
    {k a n : Nat} (pool : List Nat) (r : Nat) (s : State) (hop : ∀ v, p v → ¬p (opp v))
    (earlier : ∀ z < a+k, Satisfied p (db z)) (hs : StateSafe p k s) :
    StateSafe p k (rounds db opp a n pool r s) := by
  induction r generalizing s with
  | zero => exact hs
  | succ r ih =>
    rw [rounds]
    split
    · exact hs
    · exact ih _ (passSafe _ _ hop earlier hs)

def bits (db : Nat → List Nat) (opp : Nat → Nat) (a n nvars fuel : Nat) (pool : List Nat) :=
  let start := seedAll db a (List.range n) (nvars - nvars)
  (rounds db opp a n pool fuel (start, 0)).2

abbrev GroupOK (db : Nat → List Nat) (opp : Nat → Nat) (a n nvars fuel : Nat) (pool : List Nat) :=
  bits db opp a n nvars fuel pool &&& (2^n-1) = 2^n-1

theorem consequence {p : Nat → Prop} {db : Nat → List Nat} {opp : Nat → Nat}
    {a n nvars fuel k : Nat} {pool : List Nat} (hk : k < n) (hop : ∀ v, p v → ¬p (opp v))
    (earlier : ∀ z < a+k, Satisfied p (db z)) (ok : GroupOK db opp a n nvars fuel pool) :
    Satisfied p (db (a+k)) := by
  apply Classical.byContradiction
  intro hn
  have hz : Safe p k (nvars - nvars) := by
    intro v hv
    simp [rd] at hv
  have hs := seedAllSafe db (List.range n) _ hz hn
  have hs0 : StateSafe p k (seedAll db a (List.range n) (nvars - nvars),0) :=
    ⟨hs, by simp⟩
  have hf := roundsSafe (n := n) pool fuel _ hop earlier hs0
  have hbad : (bits db opp a n nvars fuel pool).testBit k = false := hf.2
  have hbit := congrArg (fun m : Nat => m.testBit k) ok
  change (bits db opp a n nvars fuel pool &&& (2^n-1)).testBit k = (2^n-1).testBit k at hbit
  have he : false = true := by
    simpa only [Nat.testBit_and, hbad, Bool.false_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true hk] using hbit
  exact (by decide : false ≠ true) he

def Derived (db : Nat → List Nat) (opp : Nat → Nat) (a n : Nat) (s : State) : Prop :=
  ∀ (p : Nat → Prop) (k : Nat), k < n → (∀ l, p l → ¬p (opp l)) →
    (∀ j < a+k, Satisfied p (db j)) → ¬Satisfied p (db (a+k)) → StateSafe p k s

theorem startDerived (db : Nat → List Nat) (opp : Nat → Nat) (a n m : Nat)
    (hm : seedAll db a (List.range n) 0 = m) : Derived db opp a n (m,0) := by
  intro p k _ _ _ hn
  rw [← hm]
  have hz : Safe p k 0 := by intro v hv; simp [rd] at hv
  exact ⟨seedAllSafe db (List.range n) 0 hz hn, by simp⟩

theorem nextDerived {db : Nat → List Nat} {opp : Nat → Nat} {a n : Nat} {s t : State}
    (h : Derived db opp a n s) (rows : List Nat) (he : pass db opp a n rows s = t) :
    Derived db opp a n t := by
  intro p k hk hop earlier hn
  rw [← he]
  exact passSafe rows s hop earlier (h p k hk hop earlier hn)

theorem closeDerived {db : Nat → List Nat} {opp : Nat → Nat} {a n : Nat} {s : State}
    (h : Derived db opp a n s) (he : s.2 &&& (2^n-1) = 2^n-1)
    {p : Nat → Prop} {k : Nat} (hk : k < n) (hop : ∀ v, p v → ¬p (opp v))
    (earlier : ∀ j < a+k, Satisfied p (db j)) : Satisfied p (db (a+k)) := by
  apply Classical.byContradiction
  intro hn
  have hf := (h p k hk hop earlier hn).2
  have ht := congrArg (fun v : Nat => v.testBit k) he
  have absurd : false = true := by
    simpa only [Nat.testBit_and, hf, Bool.false_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true hk] using ht
  exact Bool.noConfusion absurd

theorem seedAgree {f g : Nat → List Nat} (a : Nat) (qs : List Nat) (s : Nat)
    (he : ∀ q ∈ qs, f (a+q) = g (a+q)) : seedAll f a qs s = seedAll g a qs s := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    simp only [seedAll]
    rw [he q (by simp)]
    exact ih _ (fun z hz => he z (by simp [hz]))

theorem passAgree {f g : Nat → List Nat} (opp : Nat → Nat) (a n : Nat)
    (js : List Nat) (s : State) (he : ∀ j ∈ js, f j = g j) :
    pass f opp a n js s = pass g opp a n js s := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    simp only [pass]
    have hs : step f opp a n j s = step g opp a n j s := by
      simp only [step, he j (by simp)]
    rw [hs]
    exact ih _ (fun z hz => he z (by simp [hz]))

def Supported (tab : Nat → List Nat) (seen : Nat → Bool) (opp : Nat → Nat)
    (a n : Nat) (s : State) : Prop :=
  ∀ world : Nat → List Nat, (∀ j, seen j = true → world j = tab j) → Derived world opp a n s

theorem startSupported (tab : Nat → List Nat) (seen : Nat → Bool) (opp : Nat → Nat)
    (a n m : Nat) (hk : (List.range n).all (fun k => seen (a+k)) = true)
    (hm : seedAll tab a (List.range n) 0 = m) : Supported tab seen opp a n (m,0) := by
  intro world ag
  apply startDerived
  rw [seedAgree a (List.range n) 0 (g := tab) (fun k h => ag _ (List.all_eq_true.mp hk k h))]
  exact hm

theorem nextSupported {tab : Nat → List Nat} {seen : Nat → Bool} {opp : Nat → Nat}
    {a n : Nat} {s t : State} (h : Supported tab seen opp a n s) (js : List Nat)
    (hk : js.all seen = true) (he : pass tab opp a n js s = t) : Supported tab seen opp a n t := by
  intro world ag
  apply nextDerived (h world ag) js
  rw [passAgree opp a n js s (g := tab) (fun j hj => ag _ (List.all_eq_true.mp hk j hj))]
  exact he

end W138Parallel

namespace Trial
def d0 (i : Nat) : List Nat := (if i < 18718 then (if i < 7225 then (if i < 7148 then [122,318,814] else (if i < 7166 then [1166,1056] else [240,448,1167])) else (if i < 18660 then [319,819,1057] else (if i < 18709 then [241] else [815]))) else (if i < 18723 then (if i < 18721 then [818] else (if i < 18722 then [123] else [449])) else (if i < 18724 then [318] else (if i < 18725 then [1167] else [1057]))))
def d1 (_ : Nat) : List Nat := []
def db (i : Nat) := (if i < 18726 then d0 i else d1 i)
def z0 (i : Nat) : Bool := (if i < 18718 then (if i < 7225 then (if i < 7148 then (i == 2755) else (if i < 7166 then (i == 7148) else (i == 7166))) else (if i < 18660 then (i == 7225) else (if i < 18709 then (i == 18660) else (i == 18709)))) else (if i < 18723 then (if i < 18721 then (i == 18718) else (if i < 18722 then (i == 18721) else (i == 18722))) else (if i < 18724 then (i == 18723) else (if i < 18725 then (i == 18724) else (i == 18725)))))
def z1 (i : Nat) : Bool := (i == 18726)
def seen (i : Nat) := (if i < 18726 then z0 i else z1 i)
def opp (l : Nat) := if l%2=0 then l+1 else l-1
abbrev C := W138Parallel.Supported db seen opp 18723 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q0 : C (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0) := W138Parallel.startSupported db seen opp 18723 4 _ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1 : C (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0) := W138Parallel.nextSupported q0 [18721,18722] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2 : C (0x2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0) := W138Parallel.nextSupported q1 [18723,18724] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3 : C (0x2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e100000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0) := W138Parallel.nextSupported q2 [18709,18660] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4 : C (0x2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e100000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0) := W138Parallel.nextSupported q3 [18718,18725] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5 : C (0x2f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f100000000000000000000000000000000000000000000000000000000000000000000000000002f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3) := W138Parallel.nextSupported q4 [2755,7166] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6 : C (0xff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f4001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f500000000000000000000000000000000000000000000000000000000000000000000000000002f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,15) := W138Parallel.nextSupported q5 [7225,7148] (by decide +kernel) (by decide +kernel)
theorem checked (world : Nat → List Nat) (agrees : ∀ j, seen j = true → world j = db j) {p : Nat → Prop} {k : Nat} (hk : k < 4) (hop : ∀ v, p v → ¬p (opp v)) (h : ∀ j < 18723+k, W138Parallel.Satisfied p (world j)) : W138Parallel.Satisfied p (world (18723+k)) := W138Parallel.closeDerived (q6 world agrees) (by decide +kernel) hk hop h
#print axioms checked
end Trial
