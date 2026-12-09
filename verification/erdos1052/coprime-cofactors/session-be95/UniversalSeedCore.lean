module
prelude
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Omega
public import Init.Tactics
public import Init.RCases
public import Init.ByCases
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Pow

@[expose] public section
namespace Uniform53Core

def CRT : Prop := ∀ (m n a b : Nat), 0 < m → 0 < n → m.Coprime n →
  ∃ x : Nat, x%m=a%m ∧ x%n=b%n

def PrimeProgressions (P : Nat → Prop) : Prop :=
  ∀ (b : Nat) {m a : Nat}, m ≠ 0 → a.Coprime m →
    ∃ q : Nat, b<q ∧ P q ∧ q%m=a%m

def Seed (P : Nat → Prop) (k M B : Nat) : Prop :=
  ∃ d q : Nat, B<d ∧ d%2=1 ∧ d.Coprime M ∧ P q ∧
    q=2^(k+1)*d+1 ∧ q%53=2 ∧ 9∣q+1

private theorem cop_congr {x y m : Nat} (h : x%m=y%m) (hy : y.Coprime m) :
    x.Coprime m := by
  change x.gcd m = 1
  rw [Nat.gcd_comm x m, Nat.gcd_rec m x, h, ← Nat.gcd_rec m y, Nat.gcd_comm m y]
  exact hy

private theorem refine_congr {x y m n : Nat} (h : x%m=y%m) (hd : n∣m) : x%n=y%n := by
  calc x%n=(x%m)%n := (Nat.mod_mod_of_dvd x hd).symm
       _=(y%m)%n := congrArg (fun a : Nat => a%n) h
       _=y%n := Nat.mod_mod_of_dvd y hd

private theorem cop2 {n : Nat} (h : n%2=1) : n.Coprime 2 :=
  cop_congr (y:=1) h (by decide)

private theorem cop53 {n : Nat} (h : ¬53∣n) : n.Coprime 53 := by
  have hn : n%53≠0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
  have hlt : n%53<53 := Nat.mod_lt _ (by decide)
  have finite : ∀ r : Fin 53, r.val ≠ 0 → r.val.Coprime 53 := by decide
  exact cop_congr (y:=n%53) (Nat.mod_eq_of_lt hlt).symm (finite ⟨_,hlt⟩ hn)

private theorem cop_pred {t : Nat} (ht : 0<t) : (t-1).Coprime t := by
  cases t with
  | zero => omega
  | succ t => simp [Nat.Coprime]

private theorem good_seed {P : Nat → Prop} (crt : CRT) (primes : PrimeProgressions P)
    (k M B : Nat) (hM : 0<M) (h2 : ¬2∣M) (h53 : ¬53∣M) : Seed P k M B := by
  let L := 2^(k+1)
  let U := 2^(k+2)
  let A := 9*M
  let N := A*53
  have Lpos : 0<L := Nat.two_pow_pos _
  have heven : 2∣L := by
    exact ⟨2^k, by simp [L,Nat.pow_succ,Nat.mul_comm]⟩
  have Lbig : 1<L := by omega
  have hU : U=2*L := by simp [U,L,Nat.pow_succ,Nat.mul_comm]
  have posA : 0<A := Nat.mul_pos (by decide) hM
  have posN : 0<N := Nat.mul_pos posA (by decide)
  have Mcop2 : M.Coprime 2 := cop2 (by omega)
  have copA : A.Coprime 53 := (show Nat.Coprime 9 53 by decide).mul_left (cop53 h53)
  obtain ⟨x, xa, x53⟩ := crt A 53 (A-1) 2 posA (by decide) copA
  have xcop : x.Coprime N := (cop_congr xa (cop_pred posA)).mul_right (cop_congr x53 (by decide))
  have copU : U.Coprime N :=
    Nat.Coprime.pow_left (k+2) (((show Nat.Coprime 2 9 by decide).mul_right Mcop2.symm).mul_right (by decide : Nat.Coprime 2 53))
  have hOdd : (L+1)%2=1 := by omega
  have hunit : (L+1).Coprime U := Nat.Coprime.pow_right (k+2) (cop2 hOdd)
  obtain ⟨a, az, ax⟩ := crt U N (L+1) x (Nat.two_pow_pos _) posN copU
  have acop : a.Coprime (U*N) := (cop_congr az hunit).mul_right (cop_congr ax xcop)
  have Upos : 0<U := Nat.two_pow_pos _
  obtain ⟨q, large, prime, qa⟩ := primes (L*B+1) (Nat.ne_of_gt (Nat.mul_pos Upos posN)) acop
  have qu := (refine_congr qa (Nat.dvd_mul_right U N)).trans az
  have qx := (refine_congr qa (Nat.dvd_mul_left N U)).trans ax
  have q_a := (refine_congr qx (Nat.dvd_mul_right A 53)).trans xa
  have q53 := (refine_congr qx (Nat.dvd_mul_left 53 A)).trans x53
  rw [Nat.mod_eq_of_lt (by omega : A-1<A)] at q_a
  have divA : A∣q+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, q_a]
    by_cases h : A=1
    · simp [h]
    · rw [Nat.mod_eq_of_lt (by omega : 1<A), Nat.sub_add_cancel (by omega), Nat.mod_self]
  have small : L+1<U := by omega
  rw [Nat.mod_eq_of_lt small] at qu
  let t := q/U
  let d := 2*t+1
  have form : q=L*d+1 := by
    have hd := Nat.div_add_mod q U
    rw [qu] at hd
    change q=L*(2*t+1)+1
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm L 2, ← hU]
    dsimp [t]
    omega
  have dbig : B<d := by
    by_cases h : d ≤ B
    · have := Nat.mul_le_mul_left L h
      omega
    · omega
  let g := d.gcd M
  have gM : g∣M := Nat.gcd_dvd_right d M
  have gd : g∣L*d := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left d M) L
  have gp : g∣q+1 := Nat.dvd_trans gM (Nat.dvd_trans (Nat.dvd_mul_left M 9) divA)
  have g2 : g∣2 := by
    have had := Nat.dvd_sub gp gd
    rwa [show q+1-L*d=2 by omega] at had
  have gu : g=1 := Nat.eq_one_of_dvd_one (Mcop2.gcd_eq_one ▸ Nat.dvd_gcd gM g2)
  exact ⟨d,q,dbig,(by dsimp [d]; omega),gu,prime,form,q53,Nat.dvd_trans (Nat.dvd_mul_right 9 M) divA⟩

private theorem prime_to_53 {L d q : Nat} (h : q=L*d+1) (h53 : q%53=2) : d.Coprime 53 := by
  apply cop53
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hd L)
  rw [h, Nat.add_mod, hz] at h53
  contradiction

/-- Dirichlet and CRT imply the actual all-level progression, with all positive input moduli. -/
theorem seed_core {P : Nat → Prop} (crt : CRT) (primes : PrimeProgressions P)
    (k M B : Nat) (hM : 0<M) : Seed P k M B := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases h2 : 2∣M
    · obtain ⟨u,rfl⟩ := h2
      obtain ⟨d,q,big,odd,cop,pr,form,z,nine⟩ := ih u (by omega) (by omega)
      exact ⟨d,q,big,odd,(cop2 odd).mul_right cop,pr,form,z,nine⟩
    · by_cases h53 : 53∣M
      · obtain ⟨u,rfl⟩ := h53
        obtain ⟨d,q,big,odd,cop,pr,form,z,nine⟩ := ih u (by omega) (by omega)
        exact ⟨d,q,big,odd,(prime_to_53 form z).mul_right cop,pr,form,z,nine⟩
      · exact good_seed crt primes k M B hM h2 h53
end Uniform53Core
