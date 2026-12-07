import Std

namespace W51.SharpDensity

abbrev Space := Nat → Int → Bool

def IsRule30 (u : Space) : Prop :=
  ∀ t i, u (t+1) i = (u t (i-1) != (u t i || u t (i+1)))

def east (r : Int → Bool) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => r i :: east r (i+1) n

def west (r : Int → Bool) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => r i :: west r (i-1) n

def westStep (near : Bool) : List Bool → List Bool
  | x :: y :: xs => (y != (x || near)) :: westStep x (y :: xs)
  | _ => []

def eastStep (near far : Bool) : List Bool → List Bool
  | [] => []
  | [x] => [near != (x || far)]
  | x :: y :: xs => (near != (x || y)) :: eastStep x far (y :: xs)

private theorem west_step (h : IsRule30 u) (t : Nat) (n : Nat) (i : Int) :
    westStep (u t (i+1)) (west (u t) i (n+1)) = west (u (t+1)) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [west, westStep, h]
    congr 1
    simpa only [Int.sub_add_cancel] using ih (i-1)

private theorem east_step (h : IsRule30 u) (t : Nat) (n : Nat) (i : Int) :
    eastStep (u t (i-1)) (u t (i+n)) (east (u t) i n) = east (u (t+1)) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [east, eastStep, h]
    | succ n =>
      simp only [east, eastStep, h]
      congr 1
      have e : i + ↑(n+1+1) = i+1 + ↑(n+1) := by omega
      simpa only [Int.add_sub_cancel, e] using ih (i+1)

private theorem west_snoc (u : Int → Bool) (n : Nat) (i : Int) :
    west u i (n+1) = west u i n ++ [u (i-n)] := by
  induction n generalizing i with
  | zero => simp [west]
  | succ n ih =>
    simp only [west, List.cons_append]
    rw [ih]
    congr 3 <;> omega

def westAt (c : Nat → Bool) (t : Nat) (xs : List Bool) : Nat → Bool
  | 0 => xs.headD false
  | n+1 => westAt c (t+1) (westStep (c t) xs) n

private theorem west_at (h : IsRule30 u) (T : Nat) (i : Int) (n t : Nat) :
    westAt (fun s => u (T+s) i) t (west (u (T+t)) (i-1) (n+1)) n =
      u (T+(t+n)) (i-1) := by
  induction n generalizing t with
  | zero => simp [westAt, west]
  | succ n ih =>
    simp only [westAt]
    have s := west_step h (T+t) (n+1) (i-1)
    simp only [Int.sub_add_cancel] at s
    rw [s]
    convert ih (t+1) using 1 <;> omega

def compact : List (List Bool) → List (List Bool)
  | [] => []
  | x :: xs =>
    let tail := compact xs
    if x ∈ tail then tail else x :: tail

private theorem mem_compact (v : List Bool) (xs : List (List Bool)) :
    v ∈ compact xs ↔ v ∈ xs := by
  induction xs with
  | nil => simp [compact]
  | cons x xs ih =>
    simp only [compact]
    split <;> simp_all

def words : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

private theorem east_mem (r : Int → Bool) (j : Int) (k : Nat) :
    east r j k ∈ words k := by
  induction k generalizing j with
  | zero => simp [east, words]
  | succ k ih =>
    cases hj : r j <;> simp [east, words, hj, ih]

def advance (c next v : Bool) (ss : List (List Bool)) : List (List Bool) :=
  compact (ss.flatMap (fun r =>
    if (v != (c || r.headD false)) = next then
      [eastStep c false r, eastStep c true r]
    else []))

private theorem step_mem (h : IsRule30 u) (t : Nat) (i : Int) (k : Nat)
    (ss : List (List Bool)) (rmem : east (u t) (i+1) (k+1) ∈ ss) :
    east (u (t+1)) (i+1) (k+1) ∈ advance (u t i) (u (t+1) i) (u t (i-1)) ss := by
  apply (mem_compact ..).mpr
  apply List.mem_flatMap.mpr
  refine ⟨_, rmem, ?_⟩
  have gate : (u t (i-1) != (u t i || (east (u t) (i+1) (k+1)).headD false)) =
      u (t+1) i := by simpa only [east, List.headD_cons] using (h t i).symm
  rw [if_pos gate]
  have ds := east_step h t (k+1) (i+1)
  simp only [Int.add_sub_cancel] at ds
  rw [← ds]
  cases hv : u t (i+1 + ↑(k+1)) <;> simp

def replay (c : Nat → Bool) (t : Nat) (xs : List Bool) (ss : List (List Bool)) :
    Nat → List (List Bool)
  | 0 => ss
  | n+1 =>
    replay c (t+1) (westStep (c t) xs)
      (advance (c t) (c (t+1)) (xs.headD false) ss) n

private theorem replay_mem (h : IsRule30 u) (T : Nat) (i : Int) (k n t : Nat)
    (ss : List (List Bool)) (rmem : east (u (T+t)) (i+1) (k+1) ∈ ss) :
    east (u (T+(t+n))) (i+1) (k+1) ∈
      replay (fun s => u (T+s) i) t (west (u (T+t)) (i-1) n) ss n := by
  induction n generalizing t ss with
  | zero => simpa [replay] using rmem
  | succ n ih =>
    simp only [replay]
    have sn := step_mem h (T+t) i k ss rmem
    have ws := west_step h (T+t) n (i-1)
    simp only [Int.sub_add_cancel] at ws
    rw [ws]
    simp only [west, List.headD_cons]
    have hm : T + (t+1) = T+t+1 := by omega
    have ht : T + (t+(n+1)) = T+(t+1+n) := by omega
    rw [ht]
    exact ih (t+1) _ (hm ▸ sn)

private theorem westAt_congr {c d : Nat → Bool} (t n : Nat) (xs : List Bool)
    (hc : ∀ q, t ≤ q → q < t+n → c q = d q) :
    westAt c t xs n = westAt d t xs n := by
  induction n generalizing t xs with
  | zero => rfl
  | succ n ih =>
    simp only [westAt]
    rw [hc t (by omega) (by omega)]
    apply ih
    exact fun q h₁ h₂ => hc q (by omega) (by omega)

private theorem replay_congr {c d : Nat → Bool} (t n : Nat)
    (xs : List Bool) (ss : List (List Bool))
    (hc : ∀ q, t ≤ q → q ≤ t+n → c q = d q) :
    replay c t xs ss n = replay d t xs ss n := by
  induction n generalizing t xs ss with
  | zero => rfl
  | succ n ih =>
    simp only [replay]
    rw [hc t (by omega) (by omega), hc (t+1) (by omega) (by omega)]
    apply ih
    exact fun q h₁ h₂ => hc q (by omega) (by omega)

def children (c : Nat → Bool) (n : Nat) (prefix : List Bool) (ss : List (List Bool))
    (b : Bool) : List (List Bool) :=
  advance (c n) (c (n+1)) (westAt c 0 (prefix ++ [b]) n) ss

def possible (c : Nat → Bool) : Nat → Nat → Nat → List Bool → List (List Bool) → Bool
  | 0, n, _, prefix, _ => !(replay c 0 prefix (words 8) n).isEmpty
  | f+1, n, spare, prefix, ss =>
    let descend (b : Bool) :=
      let next := children c n prefix ss b
      !next.isEmpty && possible c f (n+1) (spare - b.toNat) (prefix ++ [b]) next
    descend false || (decide (0 < spare) && descend true)

private theorem nonempty {xs : List α} {x : α} (hx : x ∈ xs) : xs.isEmpty = false := by
  cases xs <;> simp_all

private theorem children_mem (h : IsRule30 u) (T : Nat) (i : Int) (n : Nat)
    (hc : ∀ q, q ≤ n+1 → c q = u (T+q) i)
    (ss : List (List Bool)) (hm : east (u (T+n)) (i+1) 3 ∈ ss) :
    east (u (T+(n+1))) (i+1) 3 ∈
      children c n (west (u T) (i-1) n) ss (u T ((i-1)-n)) := by
  unfold children
  rw [← west_snoc]
  rw [westAt_congr (d := fun s => u (T+s) i) 0 n _ (fun q _ hq => hc q (by omega))]
  rw [hc n (by omega), hc (n+1) (by omega)]
  have hw := west_at h T i n 0
  simp only [Nat.add_zero, Nat.zero_add] at hw
  rw [hw]
  simpa only [Nat.add_assoc] using step_mem h (T+n) i 2 ss hm

private theorem possible_of_physical (h : IsRule30 u) (T : Nat) (i : Int)
    (f n spare : Nat) (ss : List (List Bool))
    (hc : ∀ q, q ≤ n+f → c q = u (T+q) i)
    (hm : east (u (T+n)) (i+1) 3 ∈ ss)
    (sparse : (west (u T) ((i-1)-n) f).count true ≤ spare) :
    possible c f n spare (west (u T) (i-1) n) ss = true := by
  induction f generalizing n spare ss with
  | zero =>
    simp only [possible]
    rw [replay_congr (d := fun s => u (T+s) i) 0 n _ _ (fun q _ hq => hc q (by omega))]
    have e := east_mem (u T) (i+1) 8
    have m := replay_mem h T i 7 n 0 (words 8) (by simpa using e)
    simpa using nonempty (by simpa using m :
      east (u (T+n)) (i+1) 8 ∈
        replay (fun s => u (T+s) i) 0 (west (u T) (i-1) n) (words 8) n)
  | succ f ih =>
    let b := u T ((i-1)-n)
    have ready := children_mem h T i n (fun q hq => hc q (by omega)) ss hm
    change east (u (T+(n+1))) (i+1) 3 ∈
      children c n (west (u T) (i-1) n) ss b at ready
    have hc' : ∀ q, q ≤ (n+1)+f → c q = u (T+q) i := fun q hq => hc q (by omega)
    have sb : (west (u T) ((i-1)-(n+1)) f).count true ≤ spare-b.toNat := by
      have hpos : ((i-1)-n)-1 = (i-1)-(n+1) := by omega
      simp only [west, hpos] at sparse
      change (b :: _).count true ≤ spare at sparse
      cases b <;> simp_all
    have go := ih (n+1) (spare-b.toNat) _ hc' ready sb
    rw [west_snoc (u T) n (i-1)] at go
    change possible c f (n+1) (spare-b.toNat) (west (u T) (i-1) n ++ [b]) _ = true at go
    have live := nonempty ready
    cases hb : b with
    | false => simp [possible, hb, go, live] at *
    | true =>
      have positive : 0 < spare := by
        change (b :: _).count true ≤ spare at sparse
        simp [hb] at sparse
        omega
      simp [possible, hb, positive, go, live] at *

def checkWord (n p w : Nat) : Bool :=
  !(possible (fun t => w.testBit (t%p)) n 0 3 [] (words 3))

/-- A checked finite clock forces four western cells in its initial dependency cone. -/
theorem finite_density_of_check (h : IsRule30 u) (T : Nat) (i : Int) (n p w : Nat)
    (clock : ∀ t, t ≤ n → w.testBit (t%p) = u (T+t) i)
    (checked : checkWord n p w = true) :
    4 ≤ (west (u T) (i-1) n).count true := by
  apply Classical.byContradiction
  intro sparse
  have bad := possible_of_physical h T i n 0 3 (words 3) (by simpa using clock)
    (by simpa using east_mem (u T) (i+1) 3) (by simpa using (show
      (west (u T) (i-1) n).count true ≤ 3 by omega))
  simp [checkWord, bad] at checked

/-- Number of western cells for each of the first nine periods. -/
def sites : Nat → Nat
  | 1 => 8 | 2 => 22 | 3 => 17 | 4 => 28 | 5 => 20
  | 6 => 22 | 7 => 23 | 8 => 30 | 9 => 26 | _ => 0

#print axioms finite_density_of_check

end W51.SharpDensity
