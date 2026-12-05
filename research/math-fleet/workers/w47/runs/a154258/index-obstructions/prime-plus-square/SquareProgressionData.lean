import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace A154258.Squares

private def terms : Array Nat := #[0,1,1,2,3,5,8,13,21,34,55,89,144,233,377,610,987,1597,2584,4181,6765,10946,17711,28657,46368,75025,121393,196418,317811,514229,832040,1346269,2178309,3524578,5702887,9227465,14930352,24157817,39088169,63245986,102334155,165580141,267914296,433494437,701408733,1134903170,1836311903,2971215073,4807526976,7778742049,12586269025,20365011074,32951280099,53316291173,86267571272,139583862445,225851433717,365435296162,591286729879,956722026041,1548008755920,2504730781961,4052739537881,6557470319842,10610209857723,17167680177565,27777890035288,44945570212853,72723460248141,117669030460994,190392490709135,308061521170129,498454011879264,806515533049393]

def tab (n : Nat) : Nat := terms[n]?.getD 0

private theorem tableStep : ∀ i : Fin 72,
    tab (i.val+2) = tab i + tab (i.val+1) := by decide

theorem tableCorrect (i : Nat) : i < 74 → tab i = Nat.fib i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i =>
        calc
          tab (i+2) = tab i + tab (i+1) := tableStep ⟨i,by omega⟩
          _ = Nat.fib i + Nat.fib (i+1) := by
            rw [ih i (by omega) (by omega), ih (i+1) (by omega) (by omega)]
          _ = Nat.fib (i+2) := Nat.fib_add_two.symm


def bad966 : List Nat := [142,427,667,855,952]
def bad987 : List Nat := [385]

def missing (m a : Nat) : Bool :=
  (m == 966 && bad966.contains a) || (m == 987 && bad987.contains a)

def res (m a t : Nat) := (a+m - tab t ^ 2 % m) % m

def supported (m a : Nat) : Bool := (List.range 71).any (fun j =>
  let t := j+2
  let u := res m a t
  decide (u.Coprime m ∧ (u + tab t ^ 2) % m = a))

private def block (b : Nat) : Bool :=
  (List.range 20).all (fun i =>
    let m := b*20+i+1
    if m>987 then true else (List.range m).all (fun a => missing m a || supported m a))

private theorem block_0 : block 0 = true := by decide +kernel
private theorem block_1 : block 1 = true := by decide +kernel
private theorem block_2 : block 2 = true := by decide +kernel
private theorem block_3 : block 3 = true := by decide +kernel
private theorem block_4 : block 4 = true := by decide +kernel
private theorem block_5 : block 5 = true := by decide +kernel
private theorem block_6 : block 6 = true := by decide +kernel
private theorem block_7 : block 7 = true := by decide +kernel
private theorem block_8 : block 8 = true := by decide +kernel
private theorem block_9 : block 9 = true := by decide +kernel
private theorem block_10 : block 10 = true := by decide +kernel
private theorem block_11 : block 11 = true := by decide +kernel
private theorem block_12 : block 12 = true := by decide +kernel
private theorem block_13 : block 13 = true := by decide +kernel
private theorem block_14 : block 14 = true := by decide +kernel
private theorem block_15 : block 15 = true := by decide +kernel
private theorem block_16 : block 16 = true := by decide +kernel
private theorem block_17 : block 17 = true := by decide +kernel
private theorem block_18 : block 18 = true := by decide +kernel
private theorem block_19 : block 19 = true := by decide +kernel
private theorem block_20 : block 20 = true := by decide +kernel
private theorem block_21 : block 21 = true := by decide +kernel
private theorem block_22 : block 22 = true := by decide +kernel
private theorem block_23 : block 23 = true := by decide +kernel
private theorem block_24 : block 24 = true := by decide +kernel
private theorem block_25 : block 25 = true := by decide +kernel
private theorem block_26 : block 26 = true := by decide +kernel
private theorem block_27 : block 27 = true := by decide +kernel
private theorem block_28 : block 28 = true := by decide +kernel
private theorem block_29 : block 29 = true := by decide +kernel
private theorem block_30 : block 30 = true := by decide +kernel
private theorem block_31 : block 31 = true := by decide +kernel
private theorem block_32 : block 32 = true := by decide +kernel
private theorem block_33 : block 33 = true := by decide +kernel
private theorem block_34 : block 34 = true := by decide +kernel
private theorem block_35 : block 35 = true := by decide +kernel
private theorem block_36 : block 36 = true := by decide +kernel
private theorem block_37 : block 37 = true := by decide +kernel
private theorem block_38 : block 38 = true := by decide +kernel
private theorem block_39 : block 39 = true := by decide +kernel
private theorem block_40 : block 40 = true := by decide +kernel
private theorem block_41 : block 41 = true := by decide +kernel
private theorem block_42 : block 42 = true := by decide +kernel
private theorem block_43 : block 43 = true := by decide +kernel
private theorem block_44 : block 44 = true := by decide +kernel
private theorem block_45 : block 45 = true := by decide +kernel
private theorem block_46 : block 46 = true := by decide +kernel
private theorem block_47 : block 47 = true := by decide +kernel
private theorem block_48 : block 48 = true := by decide +kernel
private theorem block_49 : block 49 = true := by decide +kernel

private theorem blocks (j : Nat) (hj : j < 50) : block j = true := by
  have options : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 ∨ j=45 ∨ j=46 ∨ j=47 ∨ j=48 ∨ j=49 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30
  · exact block_31
  · exact block_32
  · exact block_33
  · exact block_34
  · exact block_35
  · exact block_36
  · exact block_37
  · exact block_38
  · exact block_39
  · exact block_40
  · exact block_41
  · exact block_42
  · exact block_43
  · exact block_44
  · exact block_45
  · exact block_46
  · exact block_47
  · exact block_48
  · exact block_49

theorem small_class {m a : Nat} (hm : 0 < m) (bound : m ≤ 987) (ha : a < m)
    (good : missing m a = false) : supported m a = true := by
  let b := (m-1)/20
  let i := (m-1)%20
  have hb : b < 50 := by dsimp [b]; omega
  have hi : i < 20 := Nat.mod_lt _ (by decide)
  have eqn : b*20+i+1=m := by dsimp [b,i]; omega
  have h := List.all_eq_true.mp (blocks b hb) i (List.mem_range.mpr hi)
  change (if b*20+i+1>987 then true else (List.range (b*20+i+1)).all
    (fun a => missing (b*20+i+1) a || supported (b*20+i+1) a)) = true at h
  rw [eqn,if_neg (by omega)] at h
  have u := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  simpa only [good,Bool.false_or] using u

theorem supported_witness {m a : Nat} (h : supported m a = true) :
    ∃ t, 1<t ∧ t≤72 ∧ ∃ u, u.Coprime m ∧ (u+Nat.fib t^2)%m=a := by
  obtain ⟨j,hj,ok⟩ := List.any_eq_true.mp h
  have bound := List.mem_range.mp hj
  have val : (res m a (j+2)).Coprime m ∧ (res m a (j+2) + tab (j+2)^2)%m=a :=
    of_decide_eq_true ok
  refine ⟨j+2,by omega,by omega,res m a (j+2),val.1,?_⟩
  rw [← tableCorrect (j+2) (by omega)]
  exact val.2

end A154258.Squares
#print axioms A154258.Squares.small_class
#print axioms A154258.Squares.supported_witness
