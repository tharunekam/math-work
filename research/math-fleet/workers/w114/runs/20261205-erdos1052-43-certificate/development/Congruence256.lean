import Mathlib

/-! A necessary congruence for products of subsets of an arbitrary list.
Odd residue classes modulo 256, up to sign, form a cyclic group of order 64.
Each set bit records a reachable exponent of 3 in this quotient. -/
namespace MathFleet.W114.Congruence256

private def ranks : Array ℕ := #[
  64,0,64,1,64,11,64,46,64,2,64,39,64,5,64,12,64,52,64,61,64,47,64,26,64,22,64,3,64,9,64,24,
  64,40,64,57,64,19,64,6,64,42,64,31,64,13,64,36,64,28,64,53,64,55,64,50,64,62,64,59,64,17,64,48,
  64,16,64,49,64,27,64,30,64,18,64,23,64,21,64,60,64,4,64,45,64,63,64,10,64,38,64,51,64,25,64,8,
  64,56,64,41,64,35,64,54,64,58,64,15,64,29,64,20,64,44,64,37,64,7,64,34,64,14,64,43,64,33,64,32,
  64,32,64,33,64,43,64,14,64,34,64,7,64,37,64,44,64,20,64,29,64,15,64,58,64,54,64,35,64,41,64,56,
  64,8,64,25,64,51,64,38,64,10,64,63,64,45,64,4,64,60,64,21,64,23,64,18,64,30,64,27,64,49,64,16,
  64,48,64,17,64,59,64,62,64,50,64,55,64,53,64,28,64,36,64,13,64,31,64,42,64,6,64,19,64,57,64,40,
  64,24,64,9,64,3,64,22,64,26,64,47,64,61,64,52,64,12,64,5,64,39,64,2,64,46,64,11,64,1,64,0]

private def rank (a : ℕ) := (ranks[a%256]?).getD 64

private theorem rank_mod (a : ℕ) : rank (a%256) = rank a := by
  simp [rank]

private theorem odd_table : ∀ a : Fin 256, a.val%2=1 → rank a.val < 64 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem multiply_table : ∀ a b : Fin 256, a.val%2=1 → b.val%2=1 →
    rank (a.val*b.val) = (rank a.val + rank b.val)%64 := by decide +kernel

private theorem rank_lt {a : ℕ} (h : a%2=1) : rank a < 64 := by
  have h' : (a%256)%2=1 := by omega
  have lt := odd_table ⟨a%256,Nat.mod_lt _ (by decide)⟩ h'
  simpa only [rank_mod] using lt

private theorem rank_mul {a b : ℕ} (ha : a%2=1) (hb : b%2=1) :
    rank (a*b) = (rank a+rank b)%64 := by
  have ha' : (a%256)%2=1 := by omega
  have hb' : (b%256)%2=1 := by omega
  calc
    rank (a*b) = rank ((a%256)*(b%256)) := by
      unfold rank
      rw [Nat.mul_mod a b 256]
    _ = (rank (a%256)+rank (b%256))%64 :=
      multiply_table ⟨a%256,Nat.mod_lt _ (by decide)⟩ ⟨b%256,Nat.mod_lt _ (by decide)⟩ ha' hb'
    _ = _ := by rw [rank_mod,rank_mod]

private def advance (mask d : ℕ) : ℕ :=
  if d=0 ∨ 64≤d then mask
  else mask ||| (((mask <<< d) % 2^64) ||| (mask >>> (64-d)))

private theorem keeps {mask i : ℕ} (d : ℕ) (h : mask.testBit i = true) :
    (advance mask d).testBit i = true := by
  unfold advance
  split
  · exact h
  · simp only [Nat.testBit_or,h,Bool.true_or]

private theorem includes {mask i d : ℕ} (hi : i<64) (hd : d<64) (h : mask.testBit i=true) :
    (advance mask d).testBit ((d+i)%64) = true := by
  by_cases hz : d=0
  · subst d
    simpa [advance,Nat.mod_eq_of_lt hi] using h
  have hn : ¬(d=0 ∨ 64≤d) := by omega
  by_cases hs : d+i < 64
  · have he : d+i-d=i := by omega
    simp [advance,hn,Nat.mod_eq_of_lt hs,Nat.testBit_or,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft,hs,show d≤d+i by omega,he,h]
  · have he : 64-d+(d+i)%64=i := by omega
    simp [advance,hn,Nat.testBit_or,Nat.testBit_shiftRight,he,h]

private def reachable : List ℕ → ℕ
  | [] => 1
  | x::xs => advance (reachable xs) (rank x)

private theorem odd_parts {a b : ℕ} (h : (a*b)%2=1) : a%2=1 ∧ b%2=1 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · simp [Nat.mul_mod a b 2,ha] at h
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · simp [Nat.mul_mod a b 2,hb] at h
  exact ⟨ha,hb⟩

private theorem covers (xs : List ℕ) (U : Finset ℕ) (sub : U ⊆ xs.toFinset)
    (odd : (∏ v ∈ U,v)%2=1) : (reachable xs).testBit (rank (∏ v ∈ U,v)) = true := by
  induction xs generalizing U with
  | nil =>
    have e : U=∅ := Finset.eq_empty_of_subset_empty (by simpa using sub)
    subst U
    decide
  | cons x xs ih =>
    have hsub : U ⊆ insert x xs.toFinset := by simpa using sub
    by_cases hx : x ∈ U
    · have hs : U.erase x ⊆ xs.toFinset := by
        intro v hv
        rcases Finset.mem_erase.mp hv with ⟨hne,hv'⟩
        exact (Finset.mem_insert.mp (hsub hv')).resolve_left hne
      have he : (∏ v ∈ U,v) = x*(∏ v ∈ U.erase x,v) :=
        (Finset.mul_prod_erase U (fun v => v) hx).symm
      rw [he] at odd ⊢
      obtain ⟨h1,h2⟩ := odd_parts odd
      rw [rank_mul h1 h2]
      exact includes (rank_lt h2) (rank_lt h1) (ih _ hs h2)
    · have hs : U ⊆ xs.toFinset := by
        intro v hv
        rcases Finset.mem_insert.mp (hsub hv) with rfl | hm
        · exact False.elim (hx hv)
        · exact hm
      exact keeps _ (ih _ hs odd)

def possible (xs : List ℕ) : Bool := (reachable xs).testBit 63

theorem possible_of_congruent {xs : List ℕ} {U : Finset ℕ} (sub : U ⊆ xs.toFinset)
    (h : (6*(∏ v ∈ U,v)-1)%2097152=1) : possible xs = true := by
  let p := ∏ v ∈ U,v
  change (6*p-1)%2097152=1 at h
  have hr : p%256=171 := by omega
  have ho : p%2=1 := by omega
  have ok := covers xs U sub ho
  have e : rank p = 63 := by
    unfold rank
    rw [hr]
    decide
  change (reachable xs).testBit (rank p) = true at ok
  simpa only [possible,e] using ok

end MathFleet.W114.Congruence256
