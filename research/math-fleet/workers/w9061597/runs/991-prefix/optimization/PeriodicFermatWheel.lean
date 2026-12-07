import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

/-! A certified modular screen for the registered four-base Fermat recurrence. -/
-- Credit: @tharunekam and @astandrik.

namespace Prefix991.PeriodicScreen

theorem periodic_power (b q d n : Nat) (hq : 1 < q) (cycle : b^d % q = 1) :
    b^n % q = b^(n%d) % q := by
  calc
    b^n % q = b^(n%d + d*(n/d)) % q := by rw [Nat.mod_add_div]
    _ = (b^(n%d) * (b^d)^(n/d)) % q := by rw [Nat.pow_add, Nat.pow_mul]
    _ = b^(n%d) % q := by
      rw [Nat.mul_mod, Nat.pow_mod (b^d) (n/d) q, cycle, Nat.one_pow,
        Nat.mod_eq_of_lt hq, Nat.mul_one, Nat.mod_mod]

theorem composite_witness {b q d r : Nat} (hq : 1 < q) (hd : 0 < d) (divides : q ∣ r)
    (cycle : b^d % q = 1) (order : ∀ i : Fin d, b^i.val % q = 1 → i.val = 0)
    (nonzero : (r-1)%d ≠ 0) : b^(r-1) % r ≠ 1 := by
  intro passed
  have hx := congrArg (fun x : Nat => x % q) passed
  change b^(r-1) % r % q = 1 % q at hx
  rw [Nat.mod_mod_of_dvd _ divides, Nat.mod_eq_of_lt hq, periodic_power b q d (r-1) hq cycle] at hx
  exact nonzero (order ⟨(r-1)%d, Nat.mod_lt _ hd⟩ hx)


private structure Entry where
  q : Nat
  b : Nat
  d : Nat
  qGt : 1 < q
  dPos : 0 < d
  base : b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7
  cycle : b^d % q = 1
  order : ∀ i : Fin d, b^i.val % q = 1 → i.val = 0

private def bad (r : Nat) (w : Entry) : Bool :=
  (r % w.q == 0) && ((r-1) % w.d != 0)

private theorem bad_rejects {r : Nat} (w : Entry) (h : bad r w = true) :
    ¬ (∀ b : Nat, (b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7) → b^(r-1) % r = 1) := by
  intro allBases
  simp only [bad, Bool.and_eq_true] at h
  obtain ⟨divides, nonzero⟩ := h
  apply composite_witness w.qGt w.dPos (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp divides))
    w.cycle w.order _ (allBases w.b w.base)
  intro z
  simp [z] at nonzero

private def e11 : Entry := ⟨11,2,10,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e13 : Entry := ⟨13,2,12,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e17 : Entry := ⟨17,3,16,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e19 : Entry := ⟨19,2,18,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e23 : Entry := ⟨23,5,22,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e29 : Entry := ⟨29,2,28,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e31 : Entry := ⟨31,3,30,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e37 : Entry := ⟨37,2,36,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e41 : Entry := ⟨41,7,40,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e43 : Entry := ⟨43,3,42,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e47 : Entry := ⟨47,5,46,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e53 : Entry := ⟨53,2,52,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e59 : Entry := ⟨59,2,58,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e61 : Entry := ⟨61,2,60,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e67 : Entry := ⟨67,2,66,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e71 : Entry := ⟨71,7,70,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e73 : Entry := ⟨73,5,72,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e79 : Entry := ⟨79,3,78,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e83 : Entry := ⟨83,2,82,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e89 : Entry := ⟨89,3,88,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e97 : Entry := ⟨97,5,96,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e101 : Entry := ⟨101,2,100,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e103 : Entry := ⟨103,5,102,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e107 : Entry := ⟨107,2,106,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e109 : Entry := ⟨109,2,36,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e113 : Entry := ⟨113,3,112,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e127 : Entry := ⟨127,3,126,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
private def e131 : Entry := ⟨131,2,130,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

private def entries : List Entry := [e11,e13,e17,e19,e23,e29,e31,e37,e41,e43,e47,e53,e59,e61,e67,e71,e73,e79,e83,e89,e97,e101,e103,e107,e109,e113,e127,e131]

def sieve (r : Nat) : Bool := decide (7 < r) && (Nat.gcd 2504268947869655908435103795582913870955290321203 r != 1) && entries.any (bad r)

theorem sieve_rejects (r : Nat) (h : sieve r = true) :
    (7 < r) ∧ ¬ (∀ b : Nat, (b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7) → b^(r-1) % r = 1) := by
  simp only [sieve, Bool.and_eq_true] at h
  obtain ⟨⟨hr, _⟩, hlist⟩ := h
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hlist
  exact ⟨of_decide_eq_true hr, bad_rejects w hw⟩

end Prefix991.PeriodicScreen


-- Credit: @tharunekam. The parameterized recursors are adapted from @astandrik’s FastSharp.
-- Every screened candidate is proved to receive exactly its registered boolean value.
namespace Prefix991.Wheel

open private FastSharp.keepLit FastSharp.runOf FastSharp.kOf FastSharp.leafF FastSharp.maxF FastSharp.cdivF FastSharp.sel FastSharp.jump FastSharp.K FastSharp.memState FastSharp.body FastSharp.sortCands FastSharp.minF FastSharp.findEnd FastSharp.lenL TernaryCheck.Cand TernaryCheck.fermat TernaryCheck.keep from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

noncomputable section

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ

private theorem fermat_false {b r : ℕ} (hb : 1 < b) (hr : b < r) (hd : b ∣ r) :
    TernaryCheck.fermat b r = false := by
  have hpow : b ∣ b ^ (r - 1) := dvd_pow_self b (by omega)
  have hmod : b ^ (r - 1) % r ≠ 1 := by
    intro he
    have hzero : (b ^ (r - 1) % r) % b = 0 := by
      rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_eq_zero_of_dvd hpow]
    rw [he, Nat.mod_eq_of_lt hb] at hzero
    omega
  unfold TernaryCheck.fermat
  rw [TernaryCheck.powMod_eq]
  simp [Nat.ne_of_gt hr, hmod]

private def smallScreen (r : ℕ) : Bool :=
  if 7 < r ∧ (r % 3 = 0 ∨ r % 5 = 0 ∨ r % 7 = 0) then false else FastSharp.keepLit r

private theorem smallScreen_eq (r : ℕ) : smallScreen r = FastSharp.keepLit r := by
  unfold smallScreen
  split
  · rename_i h
    obtain ⟨hr, h⟩ := h
    rw [FastSharp.keepLit_eq]
    unfold TernaryCheck.keep
    rcases h with h | h | h
    · simp [fermat_false (b := 3) (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)]
    · simp [fermat_false (b := 5) (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)]
    · simp [fermat_false (b := 7) (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)]
  · rfl


private theorem passesPower {b r : Nat} (hr : b < r) (h : TernaryCheck.fermat b r = true) :
    b^(r-1) % r = 1 := by
  unfold TernaryCheck.fermat at h
  rw [TernaryCheck.powMod_eq] at h
  have hx : Nat.beq r b = false := by
    cases hrb : Nat.beq r b with
    | false => rfl
    | true => exact False.elim (Nat.ne_of_gt hr (Nat.eq_of_beq_eq_true hrb))
  rw [hx] at h
  exact Nat.eq_of_beq_eq_true h

private theorem rejectsKeep {r : Nat} (s : Prefix991.PeriodicScreen.sieve r = true) :
    FastSharp.keepLit r = false := by
  obtain ⟨hr, no⟩ := Prefix991.PeriodicScreen.sieve_rejects r s
  cases accepted : FastSharp.keepLit r with
  | false => rfl
  | true =>
    rw [FastSharp.keepLit_eq] at accepted
    simp only [TernaryCheck.keep, Bool.and_eq_true] at accepted
    obtain ⟨⟨⟨⟨⟨_, _⟩, h2⟩, h3⟩, h5⟩, h7⟩ := accepted
    apply False.elim
    apply no
    intro b member
    rcases member with rfl | rfl | rfl | rfl
    · exact passesPower (by omega) h2
    · exact passesPower (by omega) h3
    · exact passesPower (by omega) h5
    · exact passesPower (by omega) h7

private def screen (r : Nat) : Bool :=
  if 7 < r ∧ (r % 3 = 0 ∨ r % 5 = 0 ∨ r % 7 = 0) then false
  else if Prefix991.PeriodicScreen.sieve r then false else FastSharp.keepLit r

private theorem screen_eq (r : Nat) : screen r = FastSharp.keepLit r := by
  unfold screen
  split
  · rename_i h
    simpa only [smallScreen, if_pos h] using smallScreen_eq r
  · split
    · exact (rejectsKeep (by assumption)).symm
    · rfl

private def scanF (accept : Nat → Bool) (P L r : Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => FastSharp.maxF acc (FastSharp.cdivF P (Nat.mul (Nat.add L 1) r)))
    (fun n ih acc =>
      FastSharp.sel (Nat.ble (FastSharp.cdivF P (Nat.mul r (Nat.sub L n))) acc) acc
        (ih (FastSharp.sel (accept (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))
          (FastSharp.maxF acc (f (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))) acc)))
    n

private def pathMassF (accept : Nat → Bool) (P L d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun r => FastSharp.cdivF (Nat.mul 2 P) (Nat.add r 1))
    (fun _ ih r => FastSharp.cdivF (Nat.add P (Nat.mul r (scanF accept P L r ih L 0))) (Nat.add r 1))
    d

private def pmLit (accept : Nat → Bool) (P r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pathMassF accept P 4 3 0)
    (fun k _ => Nat.add (pathMassF accept P 4 3 (Nat.succ k)) 0) r

private def emitW (accept : Nat → Bool) (D N : Nat) (g : List Nat) (e : Nat) (f : Nat) : Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  Nat.rec (motive := fun _ => Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      FastSharp.sel (Nat.blt (Nat.add N 1) w) acc
        (FastSharp.sel (Nat.ble w (Nat.add D 1)) (ih (Nat.mul 2 w) acc)
          (ih (Nat.mul 2 w) (FastSharp.sel (accept (Nat.sub w 1)) ((Nat.sub w 1, g, e) :: acc) acc))))
    f

private def emitV (accept : Nat → Bool) (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      FastSharp.sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (emitW accept D N g e (Nat.add N 2) (FastSharp.jump D (Nat.mul 2 m)) acc)))
    f

private def subsets (accept : Nat → Bool) (D N b : Nat) (ts : List Nat) : Nat → List Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (FastSharp.sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (emitV accept D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

private def successors (accept : Nat → Bool) (ts : List Nat) (D N b : Nat) : List TernaryCheck.Cand :=
  subsets accept D N b ts 1 [] (emitV accept D N [] b 0 1 [])

private def node (accept : Nat → Bool) (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  FastSharp.sel (FastSharp.memState fr (num, den, tops, H, sp)) 1
    (FastSharp.sel (Nat.ble (Nat.mul k.tnum den) (Nat.mul num k.tden)) 1
      (FastSharp.sel (Nat.ble (Nat.mul k.lnum den) (Nat.mul num k.lden)) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => FastSharp.body k pm leaf rec num den sp tops E
              (FastSharp.sortCands (successors accept tops D (FastSharp.minF (Nat.sub k.B 1) (Nat.mul 8 E))
                (Nat.sub (Nat.sub k.v 1) sp))))
            (FastSharp.findEnd k leaf num den t sp 128 (FastSharp.maxF D (Nat.add (Nat.mul 2 t) 1))))
          (FastSharp.maxF H (Nat.div (Nat.mul num k.tden) (Nat.sub (Nat.mul k.tnum den) (Nat.mul num k.tden))))
          (FastSharp.lenL tops))))

private def run (accept : Nat → Bool) (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => node accept k pm leaf fr ih) f

private def evaluate (accept : Nat → Bool) (s v bits : ℕ)
    (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  run accept (FastSharp.kOf s v bits) (pmLit accept (Nat.pow 2 (Nat.add bits 40)))
    (FastSharp.leafF tabs) fr 96 num den tops H sp

def runOf := evaluate screen

theorem runOf_eq (s v bits : ℕ) (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : ℕ) (tops : List ℕ) (H sp : ℕ) :
    runOf s v bits tabs fr num den tops H sp = FastSharp.runOf s v bits tabs fr num den tops H sp := by
  unfold runOf
  rw [show screen = FastSharp.keepLit from funext screen_eq]
  rfl

end
end Prefix991.Wheel
