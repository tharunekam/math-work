import W51ForcedWordRange
import W51ForcedSparseRange
import W51SevenHistory

/-! Local density conditions for a nonwhite periodic column of Rule 30.
The certified finite witness ranges for Hee-San's forced western half apply
to the instantaneous western cone at any phase, with no assumptions on the
configuration outside that cone. -/
namespace W51.ForcedPhysicalPopulation

open W51.ForcedSparseSeed (Ordered place)
open W51.ForcedPacked (cells)
open W51.ForcedPrefixes (prefix_local)

def positions (b : Nat → Bool) (lo : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => if b lo then lo :: positions b (lo+1) k else positions b (lo+1) k

private theorem weaken {a b : Nat} {xs : List Nat} (le : a≤b) (ordered : Ordered b xs) :
    Ordered a xs := by
  cases xs with
  | nil => trivial
  | cons x xs => exact ⟨Nat.le_trans le ordered.1,ordered.2⟩

private theorem sorted (b : Nat → Bool) (lo k : Nat) : Ordered lo (positions b lo k) := by
  induction k generalizing lo with
  | zero => trivial
  | succ k ih =>
    unfold positions
    split
    · exact ⟨Nat.le_refl _,ih (lo+1)⟩
    · exact weaken (Nat.le_succ lo) (ih (lo+1))

private theorem packed (b : Nat → Bool) (k lo n j : Nat) (bounded : n<2^lo) (inside : j<lo+k) :
    (place n (positions b lo k)).testBit j = if j<lo then n.testBit j else b j := by
  induction k generalizing lo n with
  | zero => exact (if_pos (by omega : j<lo)).symm
  | succ k ih =>
    have premise : j<lo+1+k := by omega
    have top := Nat.testBit_lt_two_pow bounded
    cases bit : b lo with
    | false =>
      simp only [positions,bit,Bool.false_eq_true,if_false]
      rw [ih (lo+1) n (by rw [Nat.pow_succ]; omega) premise]
      by_cases less : j<lo
      · simp [less,show j<lo+1 by omega]
      · by_cases equal : j=lo
        · subst j
          simp [top,bit]
        · simp [less,show ¬j<lo+1 by omega]
    | true =>
      simp only [positions,bit,if_true,place]
      rw [ih (lo+1) (2^lo+n) (by rw [Nat.pow_succ]; omega) premise]
      by_cases less : j<lo
      · simp [less,show j<lo+1 by omega,Nat.testBit_two_pow_add_gt less]
      · by_cases equal : j=lo
        · subst j
          simp [Nat.testBit_two_pow_add_eq,top,bit]
        · simp [less,show ¬j<lo+1 by omega]

private theorem shifted_black {w : Nat → Bool} {p : Nat} (period : ∀ t, w (t+p)=w t)
    (black : ∃ t, w t=true) (start : Nat) (positive : 0<p) : ∃ t, w (start+t)=true := by
  obtain ⟨t,on⟩ := black
  have repeats (n : Nat) : w (t+n*p)=w t := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,period,ih]
  have large : start ≤ t+start*p := by
    have scaled : start≤start*p := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left start positive
    omega
  exact ⟨t+start*p-start,by rw [show start+(t+start*p-start)=t+start*p by omega,repeats,on]⟩

private theorem started {w : Nat → Bool} {X : Nat → Nat → Bool}
    (step : W51.ForcedHalf.Evolves w X) (A : Nat) :
    W51.ForcedHalf.Evolves (fun t => w (A+t)) (fun t j => X (A+t) j) :=
  ⟨fun t => by simpa only [←Nat.add_assoc] using step.1 (A+t),
   fun t j => by simpa only [←Nat.add_assoc] using step.2 (A+t) j⟩

/-- A sparse prefix at any time forces a canonical R2 violation by the
sharp age187 even if the unobserved tail is arbitrary or infinite. -/
theorem sparse_window {w : Nat → Bool} {X : Nat → Nat → Bool} {p : Nat}
    (positive : 0<p) (small : p≤9) (period : ∀ t, w (t+p)=w t)
    (black : ∃ t, w t=true) (step : W51.ForcedHalf.Evolves w X) (A : Nat)
    (few : (positions (X A) 0 188).length≤3) :
    ∃ t, A≤t ∧ t≤A+187 ∧ w t=true ∧ X t 0=w (t+1) := by
  let u := fun t => w (A+t)
  let xs := positions (X A) 0 188
  let initial := place 0 xs
  have periodic (t : Nat) : u (t+p)=u t := by
    simpa only [u,←Nat.add_assoc] using period (A+t)
  have samePrefix (j : Nat) (hj : j<188) : X (A+0) j=cells u initial 0 j := by
    have hit := packed (X A) 188 0 0 j (by decide) (by omega)
    change X A j=(place 0 (positions (X A) 0 188)).testBit j
    simpa only [Nat.not_lt_zero,if_false] using hit.symm
  obtain ⟨t,age,on,hit⟩ := W51.ForcedSparseRange.physical p xs (sorted _ _ _) few
    positive small u periodic (shifted_black period black A positive) (cells u initial)
    (W51.ForcedPacked.physical u initial) (fun _ => rfl)
  have boundaryEq := prefix_local (started step A) (W51.ForcedPacked.physical u initial) 188
    samePrefix t 0 (by omega)
  exact ⟨A+t,by omega,by omega,on,by simpa only [u,←Nat.add_assoc] using boundaryEq.trans hit⟩

/-- The finite word census also localizes. A match to any of the first
eight seed rows through the certified deadline is sufficient, with the
zero seed available through period 25. -/
theorem small_seed_window {w : Nat → Bool} {X : Nat → Nat → Bool} {p seed : Nat}
    (positive : 0<p) (limit : p≤25) (small : seed<8) (allowed : p≤16 ∨ seed=0)
    (period : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true)
    (step : W51.ForcedHalf.Evolves w X) (A : Nat)
    (near : ∀ j, j≤(if seed=0 then 65 else 116) → X A j=seed.testBit j) :
    ∃ t, A≤t ∧ t≤A+(if seed=0 then 65 else 116) ∧ w t=true ∧ X t 0=w (t+1) := by
  let u := fun t => w (A+t)
  let D := if seed=0 then 65 else 116
  have periodic (t : Nat) : u (t+p)=u t := by
    simpa only [u,←Nat.add_assoc] using period (A+t)
  obtain ⟨t,age,on,hit⟩ := W51.ForcedWordRange.every_word seed p small positive limit
    allowed u periodic (shifted_black period black A positive)
  have samePrefix (j : Nat) (hj : j<D+1) : X (A+0) j=cells u seed 0 j := by
    apply near j
    change j≤D
    omega
  have before : 0+t<D+1 := by change t≤D at age; omega
  have boundaryEq := prefix_local (started step A) (W51.ForcedPacked.physical u seed)
    (D+1) samePrefix t 0 before
  exact ⟨A+t,by omega,Nat.add_le_add_left age A,on,
    by simpa only [u,←Nat.add_assoc] using boundaryEq.trans hit⟩

private def wall (s : Nat → Int → Bool) (T : Nat) (c : Int) (t : Nat) := s (T+t) c
private def west (s : Nat → Int → Bool) (T : Nat) (c : Int) (t j : Nat) := s (T+t) (c-1-j)

private theorem reflected (s : Nat → Int → Bool) (step : W51.SevenHistory.Evolves s) (c : Int) (T : Nat) :
    W51.ForcedHalf.Evolves (wall s T c) (west s T c) := by
  constructor
  · intro t
    have h := step (T+t) (c-1)
    simpa only [west,wall,Int.natCast_zero,Int.natCast_one,Int.sub_zero,←Nat.add_assoc,
      show c-1+1=c by omega] using h
  · intro t j
    have h := step (T+t) (c-1-((j+1:Nat):Int))
    change s (T+(t+1)) (c-1-((j+1:Nat):Int)) =
      xor (s (T+t) (c-1-((j+2:Nat):Int)))
        (s (T+t) (c-1-((j+1:Nat):Int)) || s (T+t) (c-1-(j:Int)))
    rw [←Nat.add_assoc]
    simpa only [show c-1-((j+1:Nat):Int)-1=c-1-((j+2:Nat):Int) by omega,
      show c-1-((j+1:Nat):Int)+1=c-1-(j:Int) by omega] using h

private theorem no_hit (s : Nat → Int → Bool) (step : W51.SevenHistory.Evolves s)
    (T t : Nat) (c : Int) (on : wall s T c t=true)
    (same : west s T c t 0=wall s T c (t+1)) : False := by
  have active : s (T+t) c=true := on
  have previous : s (T+t) (c-1)=s ((T+t)+1) c := by
    simpa only [west,wall,Int.natCast_zero,Int.sub_zero,←Nat.add_assoc] using same
  have law := step (T+t) c
  rw [active,Bool.true_or,←previous] at law
  cases b : s (T+t) (c-1) <;> simp [b] at law

private theorem clock_data (s : Nat → Int → Bool) (c : Int) (T p : Nat)
    (clock : ∀ t, T≤t → s (t+p) c=s t c) (black : ∃ t, T≤t ∧ s t c=true) :
    (∀ t, wall s T c (t+p)=wall s T c t) ∧ ∃ t, wall s T c t=true := by
  constructor
  · intro t
    simpa only [wall,←Nat.add_assoc] using clock (T+t) (by omega)
  · obtain ⟨t,ht,h⟩ := black
    exact ⟨t-T,by simpa only [wall,show T+(t-T)=t by omega] using h⟩

/-- In an arbitrary whole-line spacetime, a nonwhite future clock of period
at most nine requires at least four black western neighbors among the first
188 columns, at every instant from its first period onward. -/
theorem physical_density (s : Nat → Int → Bool) (step : W51.SevenHistory.Evolves s)
    (c : Int) (T p : Nat) (positive : 0<p) (small : p≤9)
    (clock : ∀ t, T≤t → s (t+p) c=s t c) (black : ∃ t, T≤t ∧ s t c=true) (A : Nat) :
    4 ≤ (positions (fun j : Nat => s (T+A) (c-1-j)) 0 188).length := by
  obtain ⟨per,on⟩ := clock_data s c T p clock black
  apply Classical.byContradiction
  intro contrary
  have few : (positions (west s T c A) 0 188).length≤3 := by
    change (positions (fun j : Nat => s (T+A) (c-1-j)) 0 188).length≤3
    omega
  obtain ⟨t,_,_,active,equals⟩ := sparse_window positive small per on (reflected s step c T) A few
  exact no_hit s step T t c active equals

/-- Every tested small seed differs somewhere in the western prefix of
every time slice of such a spacetime, irrespective of the opposite tail. -/
theorem physical_seed_mismatch (s : Nat → Int → Bool) (step : W51.SevenHistory.Evolves s)
    (c : Int) (T p seed : Nat) (positive : 0<p) (limit : p≤25) (small : seed<8)
    (allowed : p≤16 ∨ seed=0) (clock : ∀ t, T≤t → s (t+p) c=s t c)
    (black : ∃ t, T≤t ∧ s t c=true) (A : Nat) :
    ∃ j : Nat, j≤(if seed=0 then 65 else 116) ∧ s (T+A) (c-1-j) ≠ seed.testBit j := by
  classical
  obtain ⟨per,on⟩ := clock_data s c T p clock black
  apply Classical.byContradiction
  intro none
  have near (j : Nat) (hj : j≤(if seed=0 then 65 else 116)) : west s T c A j=seed.testBit j := by
    apply Classical.byContradiction
    intro diff
    exact none ⟨j,hj,diff⟩
  obtain ⟨t,_,_,active,equals⟩ := small_seed_window positive limit small allowed per on
    (reflected s step c T) A near
  exact no_hit s step T t c active equals

/-- In particular, a column of positive period at most25 with a black
phase must see a black western neighbor within distance66 at *every* time. -/
theorem physical_black_nearby (s : Nat → Int → Bool) (step : W51.SevenHistory.Evolves s)
    (c : Int) (T p : Nat) (positive : 0<p) (limit : p≤25)
    (clock : ∀ t, T≤t → s (t+p) c=s t c) (black : ∃ t, T≤t ∧ s t c=true) (A : Nat) :
    ∃ j : Nat, j≤65 ∧ s (T+A) (c-1-j)=true := by
  obtain ⟨j,within,neq⟩ := physical_seed_mismatch s step c T p 0 positive limit (by decide)
    (Or.inr rfl) clock black A
  refine ⟨j,by simpa using within,?_⟩
  cases b : s (T+A) (c-1-j) with
  | false => simp [b] at neq
  | true => rfl

/-- Continue an arbitrary western initial half-line with a prescribed wall. -/
private def driven (w : Nat → Bool) (b : Nat → Bool) : Nat → Nat → Bool
  | 0, j => b j
  | t+1, 0 => xor (driven w b t 1) (driven w b t 0 || w t)
  | t+1, j+1 => xor (driven w b t (j+2)) (driven w b t (j+1) || driven w b t j)

private theorem drives (w b : Nat → Bool) : W51.ForcedHalf.Evolves w (driven w b) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

private theorem agreement {w v : Nat → Bool} {X Y : Nat → Nat → Bool}
    (sx : W51.ForcedHalf.Evolves w X) (sy : W51.ForcedHalf.Evolves v Y)
    (initial : ∀ j, X 0 j = Y 0 j) (N : Nat) (input : ∀ t, t < N → w t = v t)
    (t : Nat) (ht : t ≤ N) (j : Nat) : X t j = Y t j := by
  induction t generalizing j with
  | zero => exact initial j
  | succ t ih =>
    have prev (j : Nat) := ih (by omega) j
    cases j with
    | zero => rw [sx.1, sy.1, prev, prev, input t (by omega)]
    | succ j => rw [sx.2, sy.2, prev, prev, prev]

private theorem factor_read {w : Nat → Bool} {p N : Nat} (pos : 0 < p)
    (per : ∀ j, j+p ≤ N → w (j+p) = w j) (t : Nat) (bound : t ≤ N) :
    w t = w (t%p) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t < p
    · rw [Nat.mod_eq_of_lt small]
    · have sum : t-p+p=t := by omega
      have lower := ih (t-p) (by omega) (by omega)
      have shift := per (t-p) (by omega)
      rw [sum] at shift
      have rem : (t-p)%p = t%p := by
        calc
          (t-p)%p = ((t-p)+p)%p := (Nat.add_mod_right (t-p) p).symm
          _ = t%p := by rw [sum]
      exact shift.trans (lower.trans (congrArg w rem))

private theorem contradiction_of_factor (s : Nat → Int → Bool)
    (step : W51.SevenHistory.Evolves s) (A D p : Nat) (c : Int)
    (pos : 0 < p) (period : ∀ j, j+p ≤ D+1 → wall s A c (j+p) = wall s A c j)
    (t : Nat) (age : t ≤ D)
    (on : wall s A c (t%p) = true)
    (hit : driven (fun j => wall s A c (j%p)) (west s A c 0) t 0 =
      wall s A c ((t+1)%p)) : False := by
  let w := wall s A c
  let v := fun j => w (j%p)
  have sample (j : Nat) (h : j ≤ D+1) : w j = v j := factor_read pos period j h
  have side := agreement (reflected s step c A) (drives v (west s A c 0))
    (fun _ => rfl) D (fun j hj => sample j (by omega)) t age 0
  exact no_hit s step A t c ((sample t (by omega)).trans on)
    (side.trans (hit.trans (sample (t+1) (by omega)).symm))

/-- The 188-cell bound already follows from 189 observed center bits. -/
theorem density_of_189_bit_factor (s : Nat → Int → Bool) (step : W51.SevenHistory.Evolves s)
    (c : Int) (A p : Nat) (pos : 0 < p) (small : p ≤ 9)
    (period : ∀ j, j+p ≤ 188 → s (A+(j+p)) c = s (A+j) c)
    (black : ∃ j, j < p ∧ s (A+j) c = true) :
    4 ≤ (positions (fun j : Nat => s A (c-1-j)) 0 188).length := by
  let v := fun j => wall s A c (j%p)
  have repeats (j : Nat) : v (j+p) = v j := by simp only [v, Nat.add_mod_right]
  obtain ⟨j, smallj, on⟩ := black
  have active : ∃ j, v j = true := ⟨j, by simpa only [v, wall, Nat.mod_eq_of_lt smallj] using on⟩
  apply Classical.byContradiction
  intro absent
  have few : (positions (driven v (west s A c 0) 0) 0 188).length ≤ 3 := by
    change (positions (fun j : Nat => s (A+0) (c-1-j)) 0 188).length ≤ 3
    omega
  obtain ⟨t, _, age, active, hit⟩ := sparse_window pos small repeats active
    (drives v (west s A c 0)) 0 few
  exact contradiction_of_factor s step A 187 p c pos period t (by omega) active hit

/-- Only 67 observed wall bits are needed for the zero seed through period 25;
118 suffice for the seven other small seeds through period 16. -/
theorem mismatch_of_short_factor (s : Nat → Int → Bool) (step : W51.SevenHistory.Evolves s)
    (c : Int) (A p seed : Nat) (pos : 0 < p) (limit : p ≤ 25) (small : seed < 8)
    (allowed : p ≤ 16 ∨ seed = 0)
    (period : ∀ j, j+p ≤ (if seed=0 then 65 else 116)+1 → s (A+(j+p)) c = s (A+j) c)
    (black : ∃ j, j < p ∧ s (A+j) c = true) :
    ∃ j : Nat, j ≤ (if seed=0 then 65 else 116) ∧ s A (c-1-j) ≠ seed.testBit j := by
  let D := if seed=0 then 65 else 116
  let v := fun j => wall s A c (j%p)
  have repeats (j : Nat) : v (j+p) = v j := by simp only [v, Nat.add_mod_right]
  obtain ⟨j, smallj, on⟩ := black
  have active : ∃ j, v j = true := ⟨j, by simpa only [v, wall, Nat.mod_eq_of_lt smallj] using on⟩
  apply Classical.byContradiction
  intro absent
  have near (j : Nat) (hj : j ≤ D) : driven v (west s A c 0) 0 j = seed.testBit j := by
    apply Classical.byContradiction
    intro diff
    exact absent ⟨j, hj, diff⟩
  obtain ⟨t, _, age, active, hit⟩ := small_seed_window pos limit small allowed repeats active
    (drives v (west s A c 0)) 0 near
  exact contradiction_of_factor s step A D p c pos period t (by omega) active hit

#print axioms density_of_189_bit_factor
#print axioms mismatch_of_short_factor

#print axioms sparse_window
#print axioms small_seed_window
#print axioms physical_density
#print axioms physical_seed_mismatch
#print axioms physical_black_nearby
end W51.ForcedPhysicalPopulation
