import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace A154258.ThreeOriginals

def Witness (n p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∃ s t : ℕ, 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p+Nat.fib s+(Nat.fib t)^2=n

def Cell (n i j d : ℕ) (ps : List ℕ) : Prop :=
  let v := Nat.fib i + (Nat.fib j)^2
  let p := n-v
  i ≤ 1 ∨ j ≤ 1 ∨ n < v ∨ p < 3 ∨ p ∈ ps ∨ (1 < d ∧ d < p ∧ p%d=0)

instance (n i j d : ℕ) (ps : List ℕ) : Decidable (Cell n i j d ps) := by
  unfold Cell
  infer_instance

theorem complete {n p : ℕ} {ps : List ℕ} (divs : Array ℕ)
    (boundS : n < Nat.fib 60) (boundT : n < (Nat.fib 32)^2)
    (cover : ∀ i : Fin 60, ∀ j : Fin 32, Cell n i.val j.val (divs[i.val*32+j.val]!) ps)
    (h : Witness n p) : p ∈ ps := by
  obtain ⟨hp, ⟨u,hu⟩,s,t,hs,ht,_,eq⟩ := h
  have lower := hp.two_le
  have big : 3 ≤ p := by omega
  have bs : s < 60 := by
    by_contra! large
    have le := Nat.fib_mono large
    omega
  have bt : t < 32 := by
    by_contra! large
    have le := Nat.pow_le_pow_left (Nat.fib_mono large) 2
    omega
  let d := divs[s*32+t]!
  have test : Cell n s t d ps := cover ⟨s,bs⟩ ⟨t,bt⟩
  change s ≤ 1 ∨ t ≤ 1 ∨ n < Nat.fib s+(Nat.fib t)^2 ∨ n-(Nat.fib s+(Nat.fib t)^2) < 3 ∨
    n-(Nat.fib s+(Nat.fib t)^2) ∈ ps ∨ (1 < d ∧ d < n-(Nat.fib s+(Nat.fib t)^2) ∧
    (n-(Nat.fib s+(Nat.fib t)^2))%d=0) at test
  have pv : n-(Nat.fib s+(Nat.fib t)^2)=p := by omega
  rw [pv] at test
  rcases test with h|h|h|h|h|⟨dl,du,dm⟩
  · omega
  · omega
  · omega
  · omega
  · exact h
  · have divides : d ∣ p := Nat.dvd_of_mod_eq_zero dm
    rcases hp.eq_one_or_self_of_dvd d divides with z|z <;> omega

def gap (m p : ℕ) : ℕ := (p-m^2)+(m^2-p)

def Axis (d : ℕ) : Prop := ∃ i j : ℕ, 1 < j ∧ j < i ∧
  (Nat.fib i=Nat.fib j+d ∨ (Nat.fib i)^2=(Nat.fib j)^2+d)

def Avoids (ds : List ℕ) (i j : ℕ) : Prop := j ≤ 1 ∨ i ≤ j ∨
  (Nat.fib i-Nat.fib j ∉ ds ∧ (Nat.fib i)^2-(Nat.fib j)^2 ∉ ds)

instance (ds : List ℕ) (i j : ℕ) : Decidable (Avoids ds i j) := by
  unfold Avoids
  infer_instance

theorem displacements_have_no_axis {ds : List ℕ} {d : ℕ} (mem : d ∈ ds)
    (bd : d < 4052739537881)
    (cells : ∀ i j : Fin 64, Avoids ds i.val j.val) : ¬Axis d := by
  rintro ⟨i,j,hj,hij,eq⟩
  have ib : i < 64 := by
    by_contra! big
    obtain ⟨k,rfl⟩ : ∃ k, i=k+2 := ⟨i-2,by omega⟩
    have kbig := Nat.fib_mono (show 62 ≤ k by omega)
    have fk : Nat.fib 62=4052739537881 := by decide +kernel
    have prev := Nat.fib_mono (show j ≤ k+1 by omega)
    have step := Nat.fib_add_two (n:=k)
    have far : Nat.fib j+4052739537881 ≤ Nat.fib (k+2) := by omega
    rcases eq with eq|eq
    · omega
    · have sq := Nat.pow_le_pow_left far 2
      nlinarith [Nat.zero_le (Nat.fib j)]
  have x : Avoids ds i j := cells ⟨i,ib⟩ ⟨j,by omega⟩
  rcases x with x|x|⟨left,right⟩
  · omega
  · omega
  · rcases eq with eq|eq
    · exact left (by rwa [show Nat.fib i-Nat.fib j=d by omega])
    · exact right (by rwa [show (Nat.fib i)^2-(Nat.fib j)^2=d by omega])

theorem separate {xs ys : List ℕ} (check : xs.all (fun x => decide (x ∉ ys)) = true)
    {p : ℕ} (x : p ∈ xs) (y : p ∈ ys) : False :=
  (of_decide_eq_true ((List.all_eq_true.mp check) p x)) y

#print axioms complete
#print axioms displacements_have_no_axis
end A154258.ThreeOriginals
