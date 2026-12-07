import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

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

private def screen (r : ℕ) : Bool :=
  if 7 < r ∧ (r % 3 = 0 ∨ r % 5 = 0 ∨ r % 7 = 0) then false else FastSharp.keepLit r

private theorem screen_eq (r : ℕ) : screen r = FastSharp.keepLit r := by
  unfold screen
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
