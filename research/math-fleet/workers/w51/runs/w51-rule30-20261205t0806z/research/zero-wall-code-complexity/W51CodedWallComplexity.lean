import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-! Uniformly coded boundary traces of a finite zero-wall Rule 30 row.
The eventual black edge diagonals and the bounded-lag complexity theorem
are the sponsor's Rule30ZeroWallDiagonals results. Its period-two free word
is one instance. Here the clock and the finite anticipation are arbitrary. -/
namespace W51.CodedWallComplexity

open Ruliology.CellularAutomata
open Rule30ZeroBoundary
open Rule30ZeroWallDiagonals (E_black_unbounded factorCount complexity_of_bounded_lag)
open Rule30Jen (EventuallyPeriodic)

/-- An agreement of n+a source symbols determines q*n genuine consecutive
temporal observations at the left neighbor of a fixed white wall. -/
def Reads (L f : Nat → Bool) (q a : Nat) := ∀ i j n : Nat,
  (∀ r,r<n+a → f (i+r)=f (j+r)) →
  ∀ u,u<q*n → zrow L (q*i+u) 1=zrow L (q*j+u) 1

def BoundedLag (f : Nat → Bool) := ∀ K : Nat,∃ B : Nat,∀ i j n : Nat,
  i<j → j≤n+K → (∀ r,r<n → f (i+r)=f (j+r)) → j-i≤B

private theorem seen_to_depth (L : Nat → Bool) (i j k : Nat)
    (observe : ∀ v,v<k → zrow L (i+v) 1=zrow L (j+v) 1) :
    zrow L i k=zrow L j k := by
  let cell := fun t => zrow L t 1
  have shifted (a : Nat) : zrow L a k=recon (fun s => cell (s+a)) k 0 := by
    rw [history_eq_recon L k a]
    simpa only [Nat.zero_add,cell] using recon_shift cell a k 0
  rw [shifted i,shifted j]
  apply recon_local
  intro r small
  simpa only [Nat.zero_add,cell,Nat.add_comm] using observe r small

/-- Any fixed-length binary substitution is such a code, with zero
anticipation. Its two code words may be arbitrary. -/
theorem uniform_reads (L f : Nat → Bool) (q : Nat) (pos : 0<q)
    (piece : Bool → Nat → Bool)
    (law : ∀ i r,r<q → zrow L (q*i+r) 1=piece (f i) r) : Reads L f q 0 := by
  intro i j n equal u small
  have r := Nat.mod_lt u pos
  have localIndex : u/q<n := (Nat.div_lt_iff_lt_mul pos).mpr
    (by simpa only [Nat.mul_comm] using small)
  have coord (v : Nat) : q*v+u=q*(v+u/q)+u%q := by
    rw [Nat.mul_add]
    have parts := Nat.mod_add_div u q
    omega
  rw [coord i,coord j,law _ _ r,law _ _ r,equal (u/q) localIndex]

/-- The original lag argument applies to arbitrary symbol clocks. Every
bound depends only on the slack K and the fixed row and coding parameters. -/
theorem bounded_lag {L f : Nat → Bool} {q a m : Nat} (pos : 0<q) (hm : 1≤m)
    (black : L m=true) (finite : ∀ i,m<i → L i=false) (read : Reads L f q a) :
    BoundedLag f := by
  intro K
  obtain ⟨b,hb,T,settled⟩ := E_black_unbounded hm black finite (m+q*(K+a))
  refine ⟨max (K+a) (max b T),?_⟩
  intro i j n before window eq
  by_cases room : a≤n
  · apply Nat.le_of_not_lt
    intro huge
    have bBound := Nat.le_max_left b T
    have tBound := Nat.le_max_right b T
    have both := Nat.le_max_right (K+a) (max b T)
    have timeWide : j≤q*j := by
      simpa only [Nat.mul_one,Nat.mul_comm j q] using Nat.mul_le_mul_left j pos
    have diffWide : j-i≤q*(j-i) := by
      simpa only [Nat.mul_one,Nat.mul_comm (j-i) q] using Nat.mul_le_mul_left (j-i) pos
    have dist : q*j=q*i+q*(j-i) := by
      rw [←Nat.mul_add,show i+(j-i)=j by omega]
    have bound := Nat.mul_le_mul_left q (show j≤(n-a)+(K+a) by omega)
    rw [Nat.mul_add] at bound
    let k := m+q*j-b
    have high : m+q*i<k := by dsimp [k]; omega
    have low : k≤q*(n-a) := by dsimp [k]; omega
    have early := (zrow_edge hm black finite (q*i)).2 k high
    have late : zrow L (q*j) k=true := settled (q*j) (by omega)
    have same := seen_to_depth L (q*i) (q*j) k (fun u hu =>
      read i j (n-a) (fun r hr => eq r (by omega)) u (by omega))
    exact Bool.noConfusion (early.symm.trans (same.trans late))
  · have ub := Nat.le_max_left (K+a) (max b T)
    omega

private theorem nonperiodic_of_lag {f : Nat → Bool} (lag : BoundedLag f) :
    ¬EventuallyPeriodic f := by
  rintro ⟨T,p,hp,period⟩
  obtain ⟨b,limit⟩ := lag 0
  have shifts (u : Nat) (start : T≤u) (v : Nat) : f (u+v*p)=f u := by
    induction v with
    | zero => simp only [Nat.zero_mul,Nat.add_zero]
    | succ v ih =>
      rw [Nat.succ_mul,←Nat.add_assoc,period _ (by omega),ih]
  let j := T+(b+1)*p
  have large : b+1≤(b+1)*p := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (b+1) hp
  have eq (r : Nat) (_ : r<j) : f (T+r)=f (j+r) := by
    have e := shifts (T+r) (by omega) (b+1)
    rw [show T+r+(b+1)*p=j+r by dsimp [j]; omega] at e
    exact e.symm
  have impossible := limit T j j (by dsimp [j]; omega) (by omega) eq
  dsimp [j] at impossible
  omega

/-- Fixed clock, finite anticipation, and a finite nonzero initial row
force unbounded factor-count excess for the source word. -/
theorem coded_excess {L f : Nat → Bool} {q a m : Nat} (pos : 0<q) (hm : 1≤m)
    (black : L m=true) (finite : ∀ i,m<i → L i=false) (read : Reads L f q a) :
    ∀ K,∃ N,∀ n,N≤n → n+K<factorCount f n := by
  have lag := bounded_lag pos hm black finite read
  exact complexity_of_bounded_lag (nonperiodic_of_lag lag) lag

/-- This unconditional instance uses the full white-wall temporal trace
itself. No restriction on the symbols it produces is assumed. -/
theorem whole_column_excess {L : Nat → Bool} {m : Nat} (hm : 1≤m)
    (black : L m=true) (finite : ∀ i,m<i → L i=false) :
    ∀ K,∃ N,∀ n,N≤n → n+K<factorCount (fun t => zrow L t 1) n := by
  apply coded_excess (q:=1) (a:=0) (by decide) hm black finite
  intro i j n same u hu
  simpa only [Nat.one_mul] using same u (by simpa only [Nat.one_mul] using hu)

/-- A physical trace with triple blocks b,b,!b has a compressed symbol
stream of unbounded factor-count excess. -/
theorem triple_word_excess {L : Nat → Bool} {m : Nat} (hm : 1≤m)
    (black : L m=true) (finite : ∀ i,m<i → L i=false)
    (shape : ∀ i,zrow L (3*i+1) 1=zrow L (3*i) 1 ∧
      zrow L (3*i+2) 1= !(zrow L (3*i) 1)) :
    ∀ K,∃ N,∀ n,N≤n → n+K<factorCount (fun i => zrow L (3*i) 1) n := by
  apply coded_excess (q:=3) (a:=0) (by decide) hm black finite
  apply uniform_reads _ _ _ (by decide) (fun b r => if r=2 then !b else b)
  intro i r hr
  have casesR : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases casesR with h|h|h
  · subst r; rfl
  · subst r; exact (shape i).1
  · subst r; exact (shape i).2

#print axioms uniform_reads
#print axioms bounded_lag
#print axioms coded_excess
#print axioms whole_column_excess
#print axioms triple_word_excess
end W51.CodedWallComplexity
