import SixCoprime
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
namespace A154258.DisjointFactors
open Nat A154258.Five

/-- Six genuine shifts whose positive odd residuals have pairwise disjoint prime-factor sets. -/
def HasSix (n : ℕ) := ∃ h : Fin 6 → ℕ,
  (∀ i, Eligible (h i) ∧ 3≤n-h i ∧ Odd (n-h i)) ∧
  ∀ i j, i≠j → Coprime (n-h i) (n-h j)

private def covers : Array (Array ℕ) := #[#[3,3,3,3,3],#[3,3,3,3,3],#[3,3,3,3,3],#[3,3,3,3,3],#[3,3,3,3,3],#[3,3,3,3,3],#[3,3,3,3,3],#[5,3,3,3,3],#[5,3,3,3,3],#[7,5,3,3,3],#[7,5,3,3,3],#[3,7,5,3,3],#[3,7,5,3,3],#[11,3,7,3,3],#[11,3,7,5,3],#[13,11,3,5,3],#[13,11,3,7,5],#[3,5,13,11,7],#[3,13,11,7,3],#[17,3,5,13,7],#[17,3,13,11,3],#[19,17,3,11,7],#[19,17,5,13,11],#[3,19,17,13,11],#[3,7,19,17,13],#[23,3,19,13,11],#[23,3,19,17,3],#[5,23,3,17,13],#[3,3,3,3,3],#[3,3,3,3,3],#[3,5,23,19,13],#[29,3,5,19,17],#[29,3,5,23,7]]
private def factorAt (n : ℕ) (k : Fin 5) : ℕ := (covers[n]!).getD k.val 3

private theorem table_cover (n : Fin 33) : n.val≠28 → n.val≠29 → ∀ s t : Fin 9,
    2≤s.val → 2≤t.val → (fib s.val%2=1 ∨ fib t.val%2=1) →
    let h:=fib s.val+fib t.val^2
    h+3≤n.val → (n.val-h)%2=1 →
    ∃ k : Fin 5, 1<factorAt n.val k ∧ factorAt n.val k ∣ n.val-h := by
  fin_cases n <;> decide

private theorem covered {n h : ℕ} (cap : n<33) (a : n≠28) (b : n≠29)
    (hi : Eligible h) (pos : 3≤n-h) (odd : Odd (n-h)) :
    ∃ k : Fin 5, 1<factorAt n k ∧ factorAt n k ∣ n-h := by
  obtain ⟨s,t,hs,ht,parity,sum⟩ := hi
  have si : s<9 := by
    by_contra! bad
    have f := fib_mono bad
    change 34≤fib s at f
    omega
  have ti : t<9 := by
    by_contra! bad
    have f := fib_mono bad
    change 34≤fib t at f
    have f2 : 1156≤fib t^2 := by simpa only [pow_two] using Nat.mul_le_mul f f
    omega
  have par : fib s%2=1 ∨ fib t%2=1 := by rcases parity with ⟨k,e⟩ | ⟨k,e⟩ <;> omega
  obtain ⟨u,hu⟩ := odd
  subst h
  have room : fib s+fib t^2+3≤n := by omega
  have residual : (n-(fib s+fib t^2))%2=1 := by omega
  exact table_cover ⟨n,cap⟩ a b ⟨s,si⟩ ⟨t,ti⟩ hs ht par room residual

private theorem excluded {n : ℕ} (cap : n<33) (a : n≠28) (b : n≠29) : ¬HasSix n := by
  rintro ⟨h,items,coprime⟩
  have factors (i : Fin 6) : ∃ k : Fin 5, 1<factorAt n k ∧ factorAt n k ∣ n-h i :=
    covered cap a b (items i).1 (items i).2.1 (items i).2.2
  choose g nontrivial divides using factors
  have inj : Function.Injective g := by
    intro i j same
    by_contra diff
    have a1 := divides i
    have b1 := divides j
    rw [←same] at b1
    have d := Nat.dvd_gcd a1 b1
    rw [(coprime i j diff).gcd_eq_one] at d
    have bound := Nat.le_of_dvd Nat.one_pos d
    have large := nontrivial i
    omega
  have impossible := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin] at impossible
  omega

private theorem positive_of_safe (n : ℕ) (w : Fin 6→Stamp)
    (v : ∀ i, Verified (w i)) (safe : Safe w n) : HasSix n := by
  refine ⟨fun i => (w i).1,?_,?_⟩
  · intro i
    obtain ⟨a,b,par,sum,_⟩ := v i
    have hodd (x : ℕ) (hx : x%2=1) : Odd x := ⟨x/2,by omega⟩
    have es : Eligible (w i).1 :=
      ⟨(w i).2.1,(w i).2.2,a,b,par.imp (hodd _) (hodd _),sum⟩
    have item := safe.1 i
    change Eligible (w i).1 ∧ 3≤n-(w i).1 ∧ Odd (n-(w i).1)
    exact ⟨es,by omega,hodd _ item.2⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact (safe.2 i j h).2
    · exact (safe.2 j i h).2.symm

theorem six_coprime_iff (n : ℕ) : HasSix n ↔ n=28 ∨ n=29 ∨ 33≤n := by
  constructor
  · intro h
    by_contra! bad
    exact excluded (by omega) bad.1 bad.2.1 h
  · intro e
    rcases e with rfl | rfl | hn
    · exact positive_of_safe 28 (small 28) (small_verified _) (by decide)
    · exact positive_of_safe 29 (small 29) (small_verified _) (by decide)
    · obtain ⟨h,items,comp⟩ := six_coprime_candidates n hn
      refine ⟨h,fun i => ⟨(items i).1,(items i).2.2⟩,?_⟩
      intro i j ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact (comp i j lt).2
      · exact (comp j i gt).2.symm

#print axioms six_coprime_iff
end A154258.DisjointFactors
