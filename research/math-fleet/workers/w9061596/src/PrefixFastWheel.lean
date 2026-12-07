import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1

-- The evaluator architecture and literal recursor definitions are due to astandrik's K4Split.
-- This module moves its four-base Fermat tests behind an equivalent small-divisor sieve.
namespace PrefixFastWheel

open private TernaryCheck.Cand TernaryCheck.State TernaryCheck.keep TernaryCheck.fermat
  TernaryCheck.powMod FastSharp.keepLit FastSharp.runOf
  FastSharp.sel FastSharp.maxF FastSharp.minF FastSharp.cdivF FastSharp.jump FastSharp.memState FastSharp.findEnd FastSharp.body FastSharp.sortCands FastSharp.lenL FastSharp.kOf FastSharp.leafF FastSharp.K
  FastSharp.K.tnum FastSharp.K.tden FastSharp.K.lnum FastSharp.K.lden FastSharp.K.B FastSharp.K.v from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

private theorem rejects_divisor {q r : ℕ} (hq : 1 < q) (hr : q < r) (hd : q ∣ r) :
    TernaryCheck.fermat q r = false := by
  have modzero : q^(r-1) % q = 0 := by
    have ex : r-1 = (r-2)+1 := by omega
    simp [ex, pow_succ]
  have hp : TernaryCheck.powMod q (r-1) r ≠ 1 := by
    rw [TernaryCheck.powMod_eq]
    intro one
    have both := congrArg (fun a : ℕ => a%q) one
    change (q^(r-1)%r)%q = 1%q at both
    rw [Nat.mod_mod_of_dvd _ hd, modzero, Nat.mod_eq_of_lt hq] at both
    contradiction
  unfold TernaryCheck.fermat
  rw [TernaryCheck.beq_false (by omega : r ≠ q), TernaryCheck.beq_false hp] <;> rfl

noncomputable section

private def quickAux (r : ℕ) : Bool :=
  if 7 < r ∧ (r % 3 = 0 ∨ r % 5 = 0 ∨ r % 7 = 0) then false else FastSharp.keepLit r

private theorem quickAux_eq (r : ℕ) : quickAux r = FastSharp.keepLit r := by
  unfold quickAux
  split
  · rename_i cond
    symm
    rw [FastSharp.keepLit_eq]
    unfold TernaryCheck.keep
    rcases cond with ⟨hr,h3|h5|h7⟩
    · have fail := rejects_divisor (q:=3) (by decide) (by omega : 3 < r) (Nat.dvd_of_mod_eq_zero h3)
      simp [fail]
    · have fail := rejects_divisor (q:=5) (by decide) (by omega : 5 < r) (Nat.dvd_of_mod_eq_zero h5)
      simp [fail]
    · have fail := rejects_divisor (q:=7) (by decide) hr (Nat.dvd_of_mod_eq_zero h7)
      simp [fail]
  · rfl

private def quick (r : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => quickAux (Nat.succ n)) r

private theorem quick_eq (r : ℕ) : quick r = FastSharp.keepLit r := by
  cases r with
  | zero => rfl
  | succ n => exact quickAux_eq (n+1)

private def with_scanF (oracle : Nat → Bool) (P L r : Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun acc => FastSharp.maxF acc (FastSharp.cdivF P (Nat.mul (Nat.add L 1) r)))
    (fun n ih acc =>
      FastSharp.sel (Nat.ble (FastSharp.cdivF P (Nat.mul r (Nat.sub L n))) acc) acc
        (ih (FastSharp.sel (oracle (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))
          (FastSharp.maxF acc (f (Nat.sub (Nat.mul (Nat.mul 2 r) (Nat.sub L n)) 1))) acc)))
    n

private def with_pathMassF (oracle : Nat → Bool) (P L d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun r => FastSharp.cdivF (Nat.mul 2 P) (Nat.add r 1))
    (fun _ ih r => FastSharp.cdivF (Nat.add P (Nat.mul r (with_scanF oracle P L r ih L 0))) (Nat.add r 1))
    d

private def with_pmLit (oracle : Nat → Bool) (P r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (with_pathMassF oracle P 4 3 0)
    (fun k _ => Nat.add (with_pathMassF oracle P 4 3 (Nat.succ k)) 0) r

private def with_emitW (oracle : Nat → Bool) (D N : Nat) (g : List Nat) (e : Nat) (f : Nat) : Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  Nat.rec (motive := fun _ => Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ acc => acc)
    (fun _ ih w acc =>
      FastSharp.sel (Nat.blt (Nat.add N 1) w) acc
        (FastSharp.sel (Nat.ble w (Nat.add D 1)) (ih (Nat.mul 2 w) acc)
          (ih (Nat.mul 2 w) (FastSharp.sel (oracle (Nat.sub w 1)) ((Nat.sub w 1, g, e) :: acc) acc))))
    f

private def with_emitV (oracle : Nat → Bool) (D N : Nat) (g : List Nat) (f : Nat) : Nat → Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ _ acc => acc)
    (fun _ ih e m acc =>
      FastSharp.sel (Nat.blt (Nat.add N 1) (Nat.mul 2 m)) acc
        (ih (Nat.add e 1) (Nat.mul 3 m) (with_emitW oracle D N g e (Nat.add N 2) (FastSharp.jump D (Nat.mul 2 m)) acc)))
    f

private def with_subsets (oracle : Nat → Bool) (D N b : Nat) (ts : List Nat) : Nat → List Nat → List TernaryCheck.Cand → List TernaryCheck.Cand :=
  List.rec (motive := fun _ => Nat → List Nat → List TernaryCheck.Cand → List TernaryCheck.Cand)
    (fun _ _ acc => acc)
    (fun t _ ih m g acc =>
      ih m g
        (FastSharp.sel (Nat.blt (Nat.add N 1) (Nat.mul 2 (Nat.mul m t))) acc
          (ih (Nat.mul m t) (t :: g) (with_emitV oracle D N (t :: g) b 0 (Nat.mul m t) acc))))
    ts

private def with_successors (oracle : Nat → Bool) (ts : List Nat) (D N b : Nat) : List TernaryCheck.Cand :=
  with_subsets oracle D N b ts 1 [] (with_emitV oracle D N [] b 0 1 [])

private def with_node (oracle : Nat → Bool) (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List TernaryCheck.State)
    (rec : Nat → Nat → List Nat → Nat → Nat → Nat) (num den : Nat) (tops : List Nat) (H sp : Nat) :
    Nat :=
  FastSharp.sel (FastSharp.memState fr (num, den, tops, H, sp)) 1
    (FastSharp.sel (Nat.ble (Nat.mul (FastSharp.K.tnum k) den) (Nat.mul num (FastSharp.K.tden k))) 1
      (FastSharp.sel (Nat.ble (Nat.mul (FastSharp.K.lnum k) den) (Nat.mul num (FastSharp.K.lden k))) 0
        ((fun D t => Option.rec (motive := fun _ => Nat) 0
            (fun E => FastSharp.body k pm leaf rec num den sp tops E
              (FastSharp.sortCands (with_successors oracle tops D (FastSharp.minF (Nat.sub (FastSharp.K.B k) 1) (Nat.mul 8 E))
                (Nat.sub (Nat.sub (FastSharp.K.v k) 1) sp))))
            (FastSharp.findEnd k leaf num den t sp 128 (FastSharp.maxF D (Nat.add (Nat.mul 2 t) 1))))
          (FastSharp.maxF H (Nat.div (Nat.mul num (FastSharp.K.tden k)) (Nat.sub (Nat.mul (FastSharp.K.tnum k) den) (Nat.mul num (FastSharp.K.tden k)))))
          (FastSharp.lenL tops))))

private def with_run (oracle : Nat → Bool) (k : FastSharp.K) (pm : Nat → Nat) (leaf : Nat → Nat → Nat) (fr : List TernaryCheck.State) (f : Nat) :
    Nat → Nat → List Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ => 0) (fun _ ih => with_node oracle k pm leaf fr ih) f

private def with_runOf (oracle : Nat → Bool) (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List TernaryCheck.State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  with_run oracle (FastSharp.kOf s v bits) (with_pmLit oracle (Nat.pow 2 (Nat.add bits 40))) (FastSharp.leafF tabs) fr 96 num den tops H sp

def run (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List TernaryCheck.State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) : Nat :=
  with_runOf quick s v bits tabs fr num den tops H sp

set_option maxHeartbeats 2000000 in
theorem run_eq (s v bits : Nat) (tabs : List (List (Nat × Nat) × Nat)) (fr : List TernaryCheck.State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) :
    run s v bits tabs fr num den tops H sp = FastSharp.runOf s v bits tabs fr num den tops H sp := by
  unfold run
  rw [show quick = FastSharp.keepLit from funext quick_eq]
  rfl

end
end PrefixFastWheel
