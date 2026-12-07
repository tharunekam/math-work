import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

/-! Exact radix-independent Fermat filter for @astandrik’s registered search. -/
namespace Prefix991.Radix

noncomputable section

private abbrev choose {α : Sort u} (c : Bool) (yes no : α) :=
  Bool.rec (motive := fun _ => α) no yes c

def aux (radix base modulus fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.mod 1 modulus)
    (fun _ ih exponent => choose (Nat.beq exponent 0) (Nat.mod 1 modulus)
      (Nat.mod (Nat.mul (Nat.pow (ih (Nat.div exponent radix)) radix)
        (Nat.pow base (Nat.mod exponent radix))) modulus)) fuel

theorem aux_correct (radix base modulus : Nat) (hradix : 1 < radix) :
    ∀ fuel exponent, exponent < fuel →
      aux radix base modulus fuel exponent = base^exponent % modulus := by
  intro fuel
  induction fuel with
  | zero => intro exponent he; omega
  | succ fuel ih =>
    intro exponent he
    by_cases hz : exponent = 0
    · subst exponent
      simp [aux, choose] <;> rfl
    · have hb : Nat.beq exponent 0 = false := by
        cases h : Nat.beq exponent 0 with
        | false => rfl
        | true => exact False.elim (hz (Nat.eq_of_beq_eq_true h))
      change (choose (Nat.beq exponent 0) (1 % modulus)
        ((aux radix base modulus fuel (exponent / radix))^radix *
          base^(exponent % radix) % modulus)) = _
      rw [hb]
      have hd : exponent / radix < exponent := Nat.div_lt_self (by omega) hradix
      change (aux radix base modulus fuel (exponent / radix))^radix *
        base^(exponent % radix) % modulus = _
      rw [ih _ (by omega)]
      calc
        (base^(exponent / radix) % modulus)^radix * base^(exponent % radix) % modulus =
          ((base^(exponent / radix) % modulus)^radix % modulus) *
            (base^(exponent % radix) % modulus) % modulus := Nat.mul_mod _ _ _
        _ = (base^(exponent / radix))^radix * base^(exponent % radix) % modulus := by
          rw [← Nat.pow_mod, ← Nat.mul_mod]
        _ = base^exponent % modulus := by
          rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (exponent / radix),
            Nat.add_comm, Nat.mod_add_div]

def power (radix base exponent modulus : Nat) : Nat :=
  aux radix base modulus exponent.succ exponent

theorem power_eq (radix base exponent modulus : Nat) (hradix : 1 < radix) :
    power radix base exponent modulus = power 256 base exponent modulus :=
  (aux_correct radix base modulus hradix _ _ (Nat.lt_succ_self exponent)).trans
    (aux_correct 256 base modulus (by decide) _ _ (Nat.lt_succ_self exponent)).symm

end
end Prefix991.Radix
#print axioms Prefix991.Radix.power_eq

namespace Prefix991.Radix
noncomputable section
open private FastSharp.fermatF FastSharp.keepF FastSharp.keepLit FastSharp.notExcl FastSharp.powModF from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

theorem registered_power_eq (radix base exponent modulus : Nat) (hr : 1 < radix) :
    power radix base exponent modulus = FastSharp.powModF base exponent modulus :=
  power_eq radix base exponent modulus hr

private def fermat (radix b r : Nat) : Bool :=
  choose (Nat.beq r b) true (Nat.beq (power radix b (Nat.sub r 1) r) 1)

private theorem fermat_eq (radix b r : Nat) (hr : 1 < radix) :
    fermat radix b r = FastSharp.fermatF b r := by
  unfold fermat FastSharp.fermatF
  rw [registered_power_eq _ _ _ _ hr]

private def keep (radix r : Nat) : Bool :=
  choose (Nat.blt 3 r)
    (choose (choose (Nat.blt 661 r) true (FastSharp.notExcl r))
      (choose (fermat radix 2 r) (choose (fermat radix 3 r)
        (choose (fermat radix 5 r) (fermat radix 7 r) false) false) false) false) false

def accept (radix r : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => choose (keep radix n.succ) true false) r

theorem accept_eq (radix r : Nat) (hr : 1 < radix) :
    accept radix r = FastSharp.keepLit r := by
  cases r with
  | zero => rfl
  | succ r =>
    simp only [accept, FastSharp.keepLit, keep, FastSharp.keepF, fermat_eq _ _ _ hr]

end
end Prefix991.Radix
#print axioms Prefix991.Radix.accept_eq

namespace Prefix991.Radix
open private FastSharp.keepLit FastSharp.runOf FastSharp.kOf FastSharp.leafF FastSharp.maxF FastSharp.cdivF FastSharp.sel FastSharp.jump FastSharp.K FastSharp.memState FastSharp.body FastSharp.sortCands FastSharp.minF FastSharp.findEnd FastSharp.lenL TernaryCheck.Cand TernaryCheck.fermat TernaryCheck.keep from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
noncomputable section
private abbrev State := Nat × Nat × List Nat × Nat × Nat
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


def runOf (radix : Nat) := evaluate (accept radix)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem runOf_eq (radix s v bits : Nat) (hr : 1 < radix)
    (tabs : List (List (Nat × Nat) × Nat)) (fr : List State)
    (num den : Nat) (tops : List Nat) (H sp : Nat) :
    runOf radix s v bits tabs fr num den tops H sp = FastSharp.runOf s v bits tabs fr num den tops H sp := by
  unfold runOf
  rw [show accept radix = FastSharp.keepLit from funext (fun r => accept_eq radix r hr)]
  rfl

end
end Prefix991.Radix
#print axioms Prefix991.Radix.runOf_eq
