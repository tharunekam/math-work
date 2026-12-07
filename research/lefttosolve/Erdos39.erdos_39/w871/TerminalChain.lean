prelude
import TwoLiftFiniteSelection
import LiftedInventory
import Arc123Arithmetic
import Init.Data.Fin.Lemmas
import Init.Omega
import Init.RCases

namespace Erdos39.TerminalChain
open Arc123Arithmetic
open TwoLiftGap

private def debit (i : Nat) := (width i-(c-old))/2

private def account (i : Nat) : Prop :=
  width i ≤ p ∧ (width i : Int) = (c:Int)-(old:Int)+2*(debit i:Int) ∧
  (width i:Int)%2=0 ∧
  quota (123-i) ≤ (free i*width i-debit i*debit i+(p-1))/p ∧
  free (i+1)+quota (123-i) = free i

private instance (i : Nat) : Decidable (account i) := by unfold account; infer_instance

private theorem rows (i : Nat) (hi : i < 25) : account i := by
  have h : ∀ t : Fin 25, account t.val := by decide
  exact h ⟨i,hi⟩

private theorem physical_mem {i : Nat} {pool : List Nat} (hb : ∀ x ∈ pool, x < p)
    (hi : i ∈ TwoLiftFiniteSelection.physical p pool) : i < 2*p ∧ i%p ∈ pool := by
  rcases List.mem_append.mp hi with h|h
  · have h' := hb _ h
    exact ⟨by omega, by rwa [Nat.mod_eq_of_lt h']⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have hb' := hb _ hx
    exact ⟨by omega, by simpa only [Nat.add_mod_left, Nat.mod_eq_of_lt hb'] using hx⟩

structure Block where
  origin : Nat
  ranks : List Nat

/-- A terminal step records its actual chosen ranks and precisely the remaining
free classes. The index i runs in reverse dyadic order, j=123-i. -/
def Step (i : Nat) (pool : List Nat) (b : Block) (remaining : List Nat) : Prop :=
  b.origin < 2*p ∧ b.ranks.Nodup ∧ b.ranks.length=quota (123-i) ∧
  (∀ r ∈ b.ranks, r < 2*p ∧ r%p ∈ pool ∧ low p b.origin r < (width i:Int)) ∧
  (∀ r ∈ b.ranks, r+1 ∈ b.ranks →
    (old:Int) < mark c p b.origin ((r:Int)+1)-mark c p b.origin r) ∧
  remaining.Nodup ∧ remaining.length=free (i+1) ∧
  (∀ x, x ∈ remaining ↔ x ∈ pool ∧ ∀ r ∈ b.ranks, r%p ≠ x)

theorem step_exists (i : Nat) (hi : i<25) (pool : List Nat) (nd : pool.Nodup)
    (bound : ∀ x ∈ pool, x<p) (count : pool.length=free i) :
    ∃ b remaining, Step i pool b remaining := by
  obtain ⟨hw,hwid,heven,hq,hn⟩ := rows i hi
  have hq' : quota (123-i) ≤ (pool.length*width i-debit i*debit i+(p-1))/p := by
    rwa [count]
  obtain ⟨u,hu,rs,hrs,hsize,hsel,hgood⟩ := TwoLiftFiniteSelection.select
    (p:=p) (w:=width i) (n:=debit i) (k:=quota (123-i)) (c:=(c:Int)) (W:=(old:Int))
    pool nd bound (by decide) (by decide) (by omega) hwid heven hq'
  have hg (r : Nat) (hr : r ∈ rs) : r<2*p ∧ r%p ∈ pool ∧ low p u r < (width i:Int) := by
    obtain ⟨hrp,hd⟩ := hsel _ hr
    obtain ⟨hlt,hm⟩ := physical_mem bound hrp
    exact ⟨hlt,hm,hd⟩
  obtain ⟨hnd,hcount,hm⟩ := LiftedInventory.allocate (p:=p) (u:=(u:Int)) (free:=pool) (ranks:=rs)
    (by decide) (by decide) nd hrs (fun r h => (hg r h).1)
    (fun r h => by have hlow := (hg r h).2.2; omega) (fun r h => (hg r h).2.1)
  refine ⟨⟨u,rs⟩, LiftedInventory.dropClasses pool (rs.map (·%p)),
    hu, hrs, hsize, hg, hgood, hnd, ?_, hm⟩
  omega

/-- All positive within-block mark gaps exceed the old diameter and fit
inside the requested dyadic interval. -/
theorem pair_geometry {i : Nat} (hi : i<25) {pool next : List Nat} {b : Block}
    (hs : Step i pool b next) {x y : Nat} (hx : x ∈ b.ranks) (hy : y ∈ b.ranks) (hxy : x<y) :
    (old:Int) < mark c p b.origin y-mark c p b.origin x ∧
    mark c p b.origin y-mark c p b.origin x < ((2^(123-i):Nat):Int) := by
  obtain ⟨_,_,_,hell,hadj,_,_,_⟩ := hs
  have hx' := hell x hx
  have hy' := hell y hy
  have xlim : x<1550000000000038 := hx'.1
  have ylim : y<1550000000000038 := hy'.1
  have wlim : width i ≤ 376000000000000 := Nat.min_le_left _ _
  have xl : 0≤low p b.origin x := Int.emod_nonneg _ (by decide : 2*(p:Int) ≠ 0)
  have yl : 0≤low p b.origin y := Int.emod_nonneg _ (by decide : 2*(p:Int) ≠ 0)
  have xd := hx'.2.2
  have yd := hy'.2.2
  have powerBound : (633825300114114700748351602688:Int) ≤ ((2^(123-i):Nat):Int) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_of_le (a:=2) (by decide) (show 99≤123-i by omega))
  constructor
  · by_cases he : y=x+1
    · subst y
      simpa using hadj x hx hy
    · change (322000000000000:Int) <
        (376000000000000*(y:Int)+low p b.origin y)-(376000000000000*(x:Int)+low p b.origin x)
      omega
  · change (376000000000000*(y:Int)+low p b.origin y)-(376000000000000*(x:Int)+low p b.origin x) < _
    omega

/-- Every chosen class is removed before the next row can use it. -/
inductive Chain : Nat → List Nat → List Block → List Nat → Prop where
  | stop (pool : List Nat) : Chain 25 pool [] pool
  | next {i pool b tail bs last} : Step i pool b tail → Chain (i+1) tail bs last →
      Chain i pool (b::bs) last

private theorem complete (m : Nat) : ∀ i, i+m=25 → ∀ pool : List Nat,
    pool.Nodup → (∀ x ∈ pool, x<p) → pool.length=free i →
    ∃ bs last, Chain i pool bs last ∧ bs.length=m ∧ last.length=free 25 := by
  induction m with
  | zero =>
    intro i hi pool _ _ hcount
    have h : i=25 := by omega
    subst i
    exact ⟨[],pool,.stop pool,rfl,hcount⟩
  | succ m ih =>
    intro i hi pool nd bound len
    obtain ⟨b,tail,hs⟩ := step_exists i (by omega) pool nd bound len
    have saved := hs
    obtain ⟨_,_,_,_,_,ht,hlen,hmem⟩ := hs
    obtain ⟨bs,last,chain,hsize,hfinal⟩ := ih (i+1) (by omega) tail ht
      (fun x hx => bound _ ((hmem x).mp hx).1) hlen
    exact ⟨b::bs,last,.next saved chain,congrArg Nat.succ hsize,hfinal⟩

/-- A single sequence of 25 compatible allocations at scales 123 down to 99
exists from every admissible inventory after the earlier scales. -/
theorem terminal_family (pool : List Nat) (nd : pool.Nodup)
    (bound : ∀ x ∈ pool, x<p) (len : pool.length=774797628489712) :
    ∃ bs last, Chain 0 pool bs last ∧ bs.length=25 ∧ last.length=32799248006395 := by
  have h₀ : free 0=774797628489712 := by decide
  have h₂₅ : free 25=32799248006395 := by decide
  simpa only [h₂₅] using complete 25 0 rfl pool nd bound (len.trans h₀.symm)

end Erdos39.TerminalChain
