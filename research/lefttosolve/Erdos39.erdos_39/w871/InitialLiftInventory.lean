prelude
import InitialLiftAccounting
import StationaryFamily
import ShortWindowFamily
import TerminalFamily

namespace Erdos39.InitialLiftInventory
open Arc123Arithmetic
open TwoLiftGap
open TerminalChain (Chain Block)

def ranks (k : Nat) := if k<4 then StationaryFamily.ranks k else ShortWindowFamily.ranks (k-4)
def origin (k : Nat) := if k<4 then StationaryFamily.origin k else ShortWindowFamily.origin (k-4)

theorem rank_count (k : Nat) (hk : k<27) : (ranks k).Nodup ∧ (ranks k).length=quota (72+k) := by
  by_cases h : k<4
  · simpa only [ranks,if_pos h] using StationaryFamily.rank_count h
  · rw [ranks,if_neg h,show 72+k=76+(k-4) by omega]
    exact ShortWindowFamily.rank_count _ (by omega)

theorem origin_bound (k : Nat) : origin k<2*p := by
  by_cases h : k<4
  · simpa only [origin,if_pos h] using StationaryFamily.origin_bound k
  · simpa only [origin,if_neg h] using ShortWindowFamily.origin_bound (k-4)

theorem member (k : Nat) (hk : k<27) (r : Nat) (hr : r∈ranks k) :
    r<2*p ∧ low p (origin k) r < (c:Int) := by
  by_cases h : k<4
  · rw [ranks,if_pos h] at hr
    rw [origin,if_pos h]
    exact ⟨StationaryFamily.physical_bound h hr,(StationaryFamily.member hr).2.2⟩
  · rw [ranks,if_neg h] at hr
    rw [origin,if_neg h]
    have b := (ShortWindowFamily.pool_bounds (by omega) hr).2
    exact ⟨by change r<1550000000000038; omega,(ShortWindowFamily.member hr).2.2.2⟩

theorem gap_bounds {k r s : Nat} (hk : k<27) (hr : r∈ranks k) (hs : s∈ranks k) (h : r<s) :
    (old:Int)<mark c p (origin k) s-mark c p (origin k) r ∧
    mark c p (origin k) s-mark c p (origin k) r < ((2^(72+k):Nat):Int) := by
  by_cases hst : k<4
  · rw [ranks,if_pos hst] at hr hs
    rw [origin,if_pos hst]
    rw [Int.natCast_pow]
    exact StationaryFamily.gap_bounds hst hr hs h
  · rw [ranks,if_neg hst] at hr hs
    rw [origin,if_neg hst,show 72+k=76+(k-4) by omega]
    exact ShortWindowFamily.gap_bounds (by omega) hr hs h

theorem class_exclusive {k l r s : Nat} (hk : k<27) (hl : l<27) (hr : r∈ranks k) (hs : s∈ranks l)
    (he : r%p=s%p) : k=l ∧ r=s := by
  by_cases a : k<4
  · rw [ranks,if_pos a] at hr
    by_cases b : l<4
    · rw [ranks,if_pos b] at hs
      exact StationaryFamily.class_exclusive a b hr hs he
    · rw [ranks,if_neg b] at hs
      obtain ⟨u,v⟩ := ShortWindowFamily.pool_bounds (by omega) hs
      exact False.elim (StationaryFamily.avoids_short a hr u v he)
  · rw [ranks,if_neg a] at hr
    by_cases b : l<4
    · rw [ranks,if_pos b] at hs
      obtain ⟨u,v⟩ := ShortWindowFamily.pool_bounds (by omega) hr
      exact False.elim (StationaryFamily.avoids_short b hs u v he.symm)
    · rw [ranks,if_neg b] at hs
      obtain ⟨h₁,h₂⟩ := ShortWindowFamily.class_exclusive (by omega) (by omega) hr hs he
      exact ⟨by omega,h₂⟩

def pool := InitialLiftAccounting.remaining ranks 27

private theorem net_length {n : Nat} (hlen : n+InitialLiftAccounting.spent 27=p) : n=774797628489712 := by
  have total := InitialLiftAccounting.total.1
  have target : 774797628489712+202371510307=p := by decide
  rw [total] at hlen
  exact Nat.add_right_cancel (hlen.trans target.symm)

/-- The actual unused residues after all 27 concrete initial lifted blocks.
Every class not used by any earlier rank appears exactly once. -/
theorem pool_spec : pool.Nodup ∧ pool.length=774797628489712 ∧
    ∀ x, x∈pool ↔ x<p ∧ ∀ k, k<27 → ∀ r∈ranks k, r%p≠x := by
  have hex (k l : Nat) (h : k<l) (hl : l<27) (r : Nat) (hr : r∈ranks k)
      (s : Nat) (hs : s∈ranks l) (he : r%p=s%p) : False :=
    (Nat.ne_of_lt h) (class_exclusive (by omega) hl hr hs he).1
  obtain ⟨nd,n,hm⟩ := InitialLiftAccounting.budget ranks origin rank_count member hex 27 (by decide)
  unfold pool
  exact ⟨nd,net_length n,hm⟩

/-- The terminal family is selected only after the initial 27 blocks have
spent their real classes; every terminal class is distinct from every initial class. -/
theorem terminal : ∃ bs last, Chain 0 pool bs last ∧ bs.length=25 ∧ last.length=32799248006395 ∧
    ∀ b∈bs, ∀ s∈b.ranks, ∀ k, k<27 → ∀ r∈ranks k, r%p≠s%p := by
  obtain ⟨nd,sz,hm⟩ := pool_spec
  obtain ⟨bs,last,hb,hsize,hleft⟩ := TerminalChain.terminal_family pool nd (fun x hx => ((hm x).mp hx).1)
    sz
  refine ⟨bs,last,hb,hsize,hleft,?_⟩
  intro b hmem s hs
  exact ((hm _).mp (TerminalFamily.rank_data hb b hmem s hs).2.2).2

end Erdos39.InitialLiftInventory
