prelude
import Verifier
import Init.Classical
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Int.Pow
import Init.Data.Nat.Lemmas
import Init.TacticsExtra
import Init.RCases
import Init.Omega
macro "by_contra" h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h:ident => ?_))
set_option exponentiation.threshold 1024
namespace GreenCore
abbrev lt_of_lt_of_le {a b c : Nat} := @Nat.lt_of_lt_of_le a b c
def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
class DonorLemmas : Prop where
  bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i
  bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i
  bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k)
  tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n
  tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n)
  tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x
  bit_low {n i} : Bit (low n) i ↔ i < n
  low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512
  fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d)
  masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N)))
  land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k
  advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp
  collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j, j < (collect h code s).size ∧ Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y, y < 2 ^ n ∧ Bit m (i + y)
export DonorLemmas (bit_or bit_and bit_up tiles_shift_eq tiles_bound tile_bit bit_low low_lt_512 fact_and_left masked_and_M land_lt_of_lt advance_sound splitLanes_sound collect_cover diffuse_bit)
variable [donor : DonorLemmas]
include donor
theorem active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

theorem reject6_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 r4 r5 r6 height code : Nat}
    {s : Nat × Nat} (hchk : reject6 N g r0 r1 r2 r3 r4 r5 r6 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject6 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', hm3r, hm3b, hl3r, hl3b⟩
  obtain ⟨j4, hj4_eq, hj4g, hs4_init⟩ :=
    splitLanes_sound hN hj3g ⟨fr3', fb3', hm3r, hm3b, hl3r, hl3b⟩ hm3r hm3b hl3r hl3b
  let s4 := advance (tiles (g + 4) (low N)) r4 (splitLanes (g + 3) (tiles (g + 3) (low N)) s3)
  have hs4 : StateOk N (g + 4) j4 c s4 := advance_sound hN hj4g hn r4 _ hs4_init
  rcases hs4 with ⟨fr4', fb4', hm4r, hm4b, hl4r, hl4b⟩
  obtain ⟨j5, hj5_eq, hj5g, hs5_init⟩ :=
    splitLanes_sound hN hj4g ⟨fr4', fb4', hm4r, hm4b, hl4r, hl4b⟩ hm4r hm4b hl4r hl4b
  let s5 := advance (tiles (g + 5) (low N)) r5 (splitLanes (g + 4) (tiles (g + 4) (low N)) s4)
  have hs5 : StateOk N (g + 5) j5 c s5 := advance_sound hN hj5g hn r5 _ hs5_init
  rcases hs5 with ⟨fr5', fb5', hm5r, hm5b, hl5r, hl5b⟩
  obtain ⟨j6, hj6_eq, hj6g, hs6_init⟩ :=
    splitLanes_sound hN hj5g ⟨fr5', fb5', hm5r, hm5b, hl5r, hl5b⟩ hm5r hm5b hl5r hl5b
  let s6 := advance (tiles (g + 6) (low N)) r6 (splitLanes (g + 5) (tiles (g + 5) (low N)) s5)
  have hs6 : StateOk N (g + 6) j6 c s6 := advance_sound hN hj6g hn r6 _ hs6_init
  rcases hs6 with ⟨fr6', fb6', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s6.1 s6.2) (tiles (g + 6) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  let active4 := Nat.lor active3 (Nat.shiftLeft active3 (Nat.shiftLeft 512 (g + 3)))
  let active5 := Nat.lor active4 (Nat.shiftLeft active4 (Nat.shiftLeft 512 (g + 4)))
  let active6 := Nat.lor active5 (Nat.shiftLeft active5 (Nat.shiftLeft 512 (g + 5)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have ha4 : Bit active4 (512 * j4) := by
    dsimp only [active4]; rw [tiles_shift_eq]; exact active_step hj4_eq ha3
  have ha5 : Bit active5 (512 * j5) := by
    dsimp only [active5]; rw [tiles_shift_eq]; exact active_step hj5_eq ha4
  have ha6 : Bit active6 (512 * j6) := by
    dsimp only [active6]; rw [tiles_shift_eq]; exact active_step hj6_eq ha5
  have heq : Nat.land (diffuse 9 clashes) active6 = active6 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j6) := by
    have := ha6
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j6)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 6) (low_lt_512 hN) hj6g hxpow).mp hxm)
  have hct : c x = true := fr6' x hxN hxr
  have hcf : c x = false := fb6' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

theorem branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

theorem br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

theorem packet_sound (fuel tape : Nat) (s : Nat × Nat)
    (ok : (packet fuel tape s).1 = true) : ClosedState 218 s := by
  induction fuel generalizing tape s with
  | zero => simp [packet] at ok
  | succ fuel ih =>
    cases htag : tape.testBit 0 with
    | false =>
      simp only [packet, htag] at ok
      exact reject6_sound (by decide) ok
    | true =>
      simp only [packet, htag] at ok
      have pair := Bool.and_eq_true_iff.mp ok
      exact br _ (ih _ _ pair.1) (ih _ _ pair.2)
#print axioms reject6_sound
#print axioms packet_sound
end GreenCore
