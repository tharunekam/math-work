import H1Test
import R14Basic
import H1Rank13FourSites

namespace OMA.Erdos142P21.SuffixFourteen.PhysicalCover
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.TruthColumns
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve
open SuffixThirteen (Avoid known_insert)
open FourTermInterval.GroupedMask (count_agree)

inductive Tree where
  | discard
  | finish
  | branch (site : Nat) (absent present : Tree)

def pool (on off : Nat) : Nat := mask (fun i => (permitted on).testBit i && !(off.testBit i)) 0 23

def check (on off : Nat) : Tree → Bool
  | .discard => decide (Erdos142Interval90.ShortCapacity.cap (pool on off) < 14)
  | .finish => decide (on ∈ suffixes) && decide (on = pool on off)
  | .branch i absent present => decide (i<23) && check on (off ||| 2^i) absent && check (on ||| 2^i) off present

theorem avoid_insert {s : Nat → Bool} {off i : Nat} (old : Avoid s off) (miss : s i = false) :
    Avoid s (off ||| 2^i) := by
  intro j bit
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at bit
  rcases bit with prior | eq
  · exact old j prior
  · simpa only [show j=i by omega] using miss

theorem agree {u v : Nat} (su : u < 2^23) (sv : v < 2^23)
    (below : ∀ i, i<23 → u.testBit i = v.testBit i) : u=v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<23
  · exact below i h
  · have big := Nat.pow_le_pow_right Nat.zero_lt_two (show 23≤i by omega)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le su big)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le sv big)).symm

theorem supported_pool {s : Nat→Bool} {on off : Nat} (free : Free s 90)
    (held : Known s on) (missing : Avoid s off) {i : Nat} (small : i<23) (hit : s i=true) :
    (pool on off).testBit i = true := by
  rw [pool, mask_testBit _ 0 23 i small, Nat.zero_add]
  simp only [Bool.and_eq_true]
  refine ⟨supported free held i (by omega) hit, ?_⟩
  cases bit : off.testBit i with
  | false => rfl
  | true => exact False.elim (Bool.noConfusion (hit.symm.trans (missing i bit)))

theorem sound {s : Nat→Bool} (free : Free s 90) (localFree : Free s 23) (size : count s 0 23 = 14)
    (tree : Tree) (on off : Nat) (held : Known s on) (missing : Avoid s off)
    (ok : check on off tree = true) : mask s 0 23 ∈ suffixes := by
  induction tree generalizing on off with
  | discard =>
    have cap := Erdos142Interval90.ShortCapacity.upper (pool on off) (mask_bounded _ 0 23) s
      localFree (fun _ h hit => supported_pool free held missing h hit)
    have fail : Erdos142Interval90.ShortCapacity.cap (pool on off) < 14 := of_decide_eq_true ok
    omega
  | finish =>
    obtain ⟨member, same⟩ : on ∈ suffixes ∧ on = pool on off := by
      simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using ok
    have bound : on < 2^23 := by rw [same]; exact mask_bounded _ 0 23
    have eq := agree (mask_bounded s 0 23) bound (by
      intro i small
      rw [mask_testBit s 0 23 i small,Nat.zero_add]
      cases h : s i with
      | true => exact ((congrArg (fun w : Nat => w.testBit i) same).trans (supported_pool free held missing small h)).symm
      | false =>
        cases b : on.testBit i with
        | false => rfl
        | true => exact False.elim (Bool.noConfusion (h.symm.trans (held i b).2)))
    rw [eq]
    exact member
  | branch i absent present no yes =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨room, skip⟩, take⟩ := ok
    cases h : s i with
    | false => exact no on _ held (avoid_insert missing h) skip
    | true => exact yes _ off (known_insert held (by omega) h) missing take

set_option maxRecDepth 65536
set_option maxHeartbeats 0
def certificate : Tree := (.branch 22 .discard (.branch 11 (.branch 10 (.branch 12 (.branch 9 (.branch 13 (.branch 8 .discard (.branch 15 .discard .discard)) (.branch 16 (.branch 8 (.branch 14 .discard (.branch 7 .discard (.branch 21 .discard .discard))) (.branch 15 (.branch 18 .discard (.branch 14 .discard (.branch 2 .discard (.branch 6 (.branch 7 .discard (.branch 19 .discard .discard)) .discard)))) (.branch 17 .discard (.branch 18 .discard (.branch 14 .discard (.branch 2 .discard .discard)))))) (.branch 14 (.branch 18 (.branch 8 .discard (.branch 15 .discard .discard)) .discard) (.branch 8 .discard (.branch 7 .discard (.branch 21 .discard .discard)))))) (.branch 13 (.branch 8 (.branch 14 .discard (.branch 7 .discard (.branch 21 .discard .discard))) (.branch 7 (.branch 15 .discard .discard) (.branch 15 (.branch 5 .discard (.branch 14 .discard (.branch 4 .discard (.branch 21 .discard .discard)))) (.branch 3 (.branch 14 .discard (.branch 21 .discard .discard)) .discard)))) (.branch 5 (.branch 16 (.branch 17 (.branch 8 .discard (.branch 7 .discard (.branch 1 (.branch 18 .discard .discard) .discard))) (.branch 15 .discard (.branch 8 .discard (.branch 18 .discard .discard)))) (.branch 14 (.branch 17 .discard .discard) (.branch 17 .discard .discard))) (.branch 7 .discard (.branch 6 (.branch 8 .discard (.branch 14 .discard (.branch 16 (.branch 4 .discard (.branch 2 .discard .discard)) .discard))) .discard))))) (.branch 7 (.branch 9 (.branch 13 .discard (.branch 8 .discard (.branch 16 (.branch 15 (.branch 18 .discard (.branch 0 .discard .discard)) .discard) .discard))) (.branch 15 (.branch 6 (.branch 13 (.branch 8 .discard (.branch 4 .discard .discard)) (.branch 5 (.branch 17 .discard .discard) .discard)) (.branch 18 (.branch 13 (.branch 8 .discard (.branch 4 (.branch 16 .discard (.branch 14 .discard (.branch 5 .discard (.branch 17 .discard (.branch 19 .discard (.branch 2 .discard (.branch 1 .discard (.branch 21 .discard (.branch 0 .discard .finish))))))))) .discard)) (.branch 5 (.branch 17 .discard .discard) .discard)) (.branch 16 (.branch 13 .discard (.branch 5 .discard .discard)) .discard))) (.branch 13 (.branch 8 .discard .discard) (.branch 17 (.branch 1 .discard .discard) .discard)))) (.branch 9 (.branch 8 .discard (.branch 4 .discard .discard)) (.branch 6 (.branch 15 (.branch 5 (.branch 13 .discard (.branch 8 .discard (.branch 4 .discard .discard))) (.branch 13 (.branch 8 .discard (.branch 4 .discard .discard)) (.branch 8 .discard (.branch 4 .discard .discard)))) (.branch 3 (.branch 13 (.branch 8 (.branch 14 .discard (.branch 4 .discard (.branch 21 .discard .discard))) (.branch 16 .discard .discard)) (.branch 1 (.branch 16 .discard (.branch 8 .discard .discard)) .discard)) (.branch 13 (.branch 8 .discard (.branch 16 .discard .discard)) .discard))) (.branch 5 .discard (.branch 13 .discard .discard)))))) (.branch 14 (.branch 16 (.branch 12 (.branch 9 (.branch 13 .discard (.branch 15 .discard (.branch 5 (.branch 8 .discard (.branch 18 .discard .discard)) .discard))) (.branch 8 (.branch 13 (.branch 7 .discard (.branch 5 .discard (.branch 15 .discard .discard))) (.branch 5 (.branch 17 .discard .discard) .discard)) (.branch 15 (.branch 13 .discard (.branch 5 .discard .discard)) (.branch 5 (.branch 3 .discard .discard) .discard)))) (.branch 8 (.branch 7 (.branch 9 .discard (.branch 13 .discard (.branch 5 .discard .discard))) (.branch 4 (.branch 13 .discard (.branch 5 .discard (.branch 1 (.branch 15 .discard .discard) .discard))) .discard)) (.branch 7 (.branch 15 (.branch 4 (.branch 9 .discard (.branch 13 .discard (.branch 5 .discard .discard))) (.branch 9 .discard (.branch 13 .discard (.branch 5 .discard .discard)))) (.branch 0 .discard .discard)) (.branch 4 (.branch 15 .discard (.branch 5 .discard .discard)) .discard)))) (.branch 13 (.branch 18 (.branch 5 .discard (.branch 17 .discard (.branch 15 (.branch 12 .discard .discard) (.branch 8 .discard .discard)))) (.branch 9 .discard (.branch 6 .discard (.branch 12 (.branch 17 (.branch 15 .discard (.branch 8 (.branch 0 .discard .discard) .discard)) .discard) .discard)))) (.branch 18 (.branch 12 (.branch 9 (.branch 8 .discard (.branch 15 .discard (.branch 5 .discard .discard))) (.branch 5 (.branch 17 .discard .discard) .discard)) (.branch 8 (.branch 5 .discard (.branch 9 (.branch 15 .discard .discard) .discard)) (.branch 15 .discard (.branch 5 .discard .discard)))) (.branch 8 (.branch 15 (.branch 12 .discard (.branch 6 .discard (.branch 9 .discard .discard))) .discard) (.branch 15 (.branch 9 .discard (.branch 5 .discard .discard)) .discard))))) (.branch 12 (.branch 6 (.branch 16 (.branch 9 (.branch 13 .discard (.branch 8 .discard (.branch 15 .discard (.branch 20 .discard .discard)))) (.branch 8 (.branch 13 .discard (.branch 17 .discard .discard)) (.branch 15 (.branch 4 .discard (.branch 2 (.branch 13 .discard (.branch 5 .discard .discard)) .discard)) (.branch 20 .discard .discard)))) (.branch 13 .discard (.branch 9 .discard (.branch 5 .discard .discard)))) (.branch 4 (.branch 13 .discard (.branch 17 .discard (.branch 9 (.branch 19 (.branch 8 .discard (.branch 15 (.branch 7 (.branch 16 .discard (.branch 5 .discard (.branch 3 .discard (.branch 20 .discard (.branch 1 .discard (.branch 21 .discard (.branch 0 .discard .finish))))))) .discard) .discard)) .discard) .discard))) (.branch 7 (.branch 9 .discard (.branch 3 (.branch 13 .discard (.branch 5 .discard .discard)) .discard)) .discard))) (.branch 13 (.branch 7 (.branch 9 .discard (.branch 6 (.branch 4 .discard (.branch 15 .discard (.branch 5 .discard .discard))) .discard)) (.branch 6 .discard .discard)) (.branch 7 (.branch 9 .discard (.branch 5 .discard .discard)) (.branch 6 .discard .discard)))))) (.branch 10 (.branch 12 (.branch 9 (.branch 13 (.branch 8 (.branch 14 .discard (.branch 7 .discard (.branch 15 .discard .discard))) (.branch 14 (.branch 15 .discard .discard) (.branch 15 (.branch 7 .discard (.branch 21 .discard .discard)) (.branch 7 .discard .discard)))) (.branch 15 (.branch 16 (.branch 8 (.branch 14 .discard (.branch 17 .discard (.branch 7 .discard (.branch 21 .discard .discard)))) (.branch 14 (.branch 18 .discard .discard) (.branch 18 .discard .discard))) (.branch 6 (.branch 14 .discard (.branch 8 (.branch 20 (.branch 7 .discard (.branch 21 .discard .discard)) .discard) .discard)) .discard)) (.branch 7 (.branch 8 .discard .discard) (.branch 8 (.branch 14 .discard (.branch 21 .discard .discard)) .discard)))) (.branch 13 (.branch 7 (.branch 8 (.branch 14 .discard (.branch 4 (.branch 15 .discard (.branch 17 (.branch 3 (.branch 6 .discard (.branch 16 .discard .discard)) .discard) .discard)) .discard)) (.branch 14 (.branch 15 .discard .discard) (.branch 15 .discard (.branch 4 .discard .discard)))) (.branch 15 (.branch 8 .discard (.branch 14 .discard (.branch 4 .discard .discard))) (.branch 8 .discard .discard))) (.branch 5 (.branch 17 .discard .discard) .discard))) (.branch 13 (.branch 7 (.branch 9 (.branch 8 .discard (.branch 4 (.branch 14 (.branch 15 .discard .discard) .discard) .discard)) (.branch 15 (.branch 6 (.branch 8 (.branch 14 .discard (.branch 4 .discard .discard)) (.branch 14 (.branch 4 .discard .discard) .discard)) (.branch 16 (.branch 18 (.branch 8 .discard (.branch 14 .discard .discard)) (.branch 14 .discard (.branch 4 .discard .discard))) .discard)) (.branch 8 (.branch 16 .discard (.branch 5 .discard (.branch 4 .discard (.branch 1 .discard (.branch 0 .discard (.branch 14 (.branch 17 .discard (.branch 20 .discard (.branch 3 (.branch 2 .discard (.branch 19 (.branch 21 .discard .finish) .finish)) (.branch 19 .discard .finish)))) (.branch 3 (.branch 2 .discard (.branch 20 .discard (.branch 21 .discard .finish))) .discard))))))) (.branch 16 .discard .discard)))) (.branch 15 (.branch 8 .discard (.branch 4 .discard .discard)) (.branch 18 (.branch 9 (.branch 8 (.branch 14 .discard (.branch 21 .discard .discard)) .discard) (.branch 8 (.branch 14 .discard (.branch 21 .discard .discard)) (.branch 16 .discard .discard))) .discard))) (.branch 9 (.branch 17 (.branch 16 (.branch 8 (.branch 7 .discard (.branch 15 .discard .discard)) (.branch 15 (.branch 4 .discard .discard) (.branch 7 .discard .discard))) (.branch 8 (.branch 6 (.branch 18 (.branch 7 .discard (.branch 15 .discard (.branch 5 .discard (.branch 4 .discard (.branch 2 .discard (.branch 20 .discard (.branch 1 .discard (.branch 21 .discard (.branch 0 .discard .finish))))))))) .discard) .discard) .discard)) (.branch 8 .discard (.branch 4 (.branch 5 .discard (.branch 18 (.branch 16 .discard .discard) .discard)) .discard))) (.branch 5 (.branch 17 .discard .discard) .discard)))) (.branch 12 (.branch 9 (.branch 14 (.branch 16 (.branch 18 .discard (.branch 13 (.branch 15 .discard (.branch 5 (.branch 7 .discard (.branch 1 .discard .discard)) .discard)) (.branch 8 (.branch 7 .discard (.branch 6 .discard (.branch 5 .discard (.branch 15 (.branch 17 .discard (.branch 2 .discard (.branch 21 .discard (.branch 0 .discard (.branch 19 (.branch 20 .discard (.branch 3 (.branch 1 .discard .finish) .finish)) (.branch 3 .discard .finish)))))) .discard)))) (.branch 15 (.branch 4 (.branch 5 (.branch 7 .discard (.branch 19 (.branch 6 .discard (.branch 17 .discard (.branch 2 .discard (.branch 20 .discard (.branch 1 .discard (.branch 21 .discard (.branch 0 .discard .finish))))))) .discard)) .discard) .discard) .discard)))) (.branch 13 (.branch 6 .discard (.branch 18 (.branch 7 .discard (.branch 15 .discard .discard)) .discard)) (.branch 6 .discard .discard))) (.branch 8 (.branch 6 .discard .discard) (.branch 7 .discard (.branch 4 (.branch 15 .discard .discard) .discard)))) (.branch 13 (.branch 14 (.branch 15 .discard (.branch 7 (.branch 5 .discard (.branch 16 .discard (.branch 6 .discard .discard))) (.branch 4 (.branch 6 .discard (.branch 16 (.branch 17 .discard (.branch 18 .discard (.branch 2 .discard (.branch 20 .discard (.branch 1 .discard (.branch 21 .discard (.branch 0 .discard .finish))))))) .discard)) .discard))) (.branch 4 (.branch 6 .discard .discard) (.branch 7 .discard .discard))) (.branch 5 (.branch 14 .discard .discard) .discard))) (.branch 14 (.branch 8 (.branch 7 (.branch 16 .discard (.branch 6 .discard (.branch 18 (.branch 15 .discard (.branch 5 .discard .discard)) .discard))) (.branch 6 .discard (.branch 4 (.branch 18 (.branch 15 .discard (.branch 16 .discard .discard)) .discard) .discard))) (.branch 16 (.branch 4 .discard .discard) .discard)) (.branch 6 .discard .discard))))))
theorem checked : check 0 0 certificate = true := by decide +kernel

theorem exhaustive {s : Nat→Bool} (free : Free s 23) (size : count s 0 23 = 14) :
    mask s 0 23 ∈ suffixes := by
  let v := fun i => decide (i<23) && s i
  have local_eq (i : Nat) (hi : i<23) : v i = s i := by
    simp only [v, decide_eq_true hi, Bool.true_and]
  have wholeFree : Free v 90 := by
    intro a d hd _ p q r t
    simp only [v, Bool.and_eq_true, decide_eq_true_eq] at p q r t
    exact free a d hd t.1 p.2 q.2 r.2 t.2
  have short : Free v 23 := by
    intro a d hd last p q r t
    exact wholeFree a d hd (by omega) p q r t
  have card : count v 0 23 = 14 :=
    (count_agree (s:=v) (t:=s) 0 23 (fun j _ hi => local_eq j (by omega))).trans size
  have result := sound wholeFree short card certificate 0 0 (by intro i hit; simp at hit)
    (by intro i hit; simp at hit) checked
  have equality := agree (mask_bounded v 0 23) (mask_bounded s 0 23) (by
    intro i small
    rw [mask_testBit v 0 23 i small, mask_testBit s 0 23 i small, Nat.zero_add]
    exact local_eq i small)
  simpa only [equality] using result

#print axioms checked
#print axioms exhaustive
end OMA.Erdos142P21.SuffixFourteen.PhysicalCover
