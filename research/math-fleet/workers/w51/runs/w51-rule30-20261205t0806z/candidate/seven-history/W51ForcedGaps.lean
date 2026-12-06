import W51ForcedHalf

/-! A common temporal period for the driver and the first western
column produces the same period throughout the western half. If the
driver contains black, an initial white interval of length 2(T+p)-1
is already impossible when the clock starts at T and p is at least
two. No finite-support hypothesis is needed. -/
namespace W51.ForcedGaps
open W51.ForcedHalf

private theorem solve_west {a b c : Bool} (h : a=xor b c) : b=xor a c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem column_clocks {w X} (ex : Evolves w X) (T p : Nat)
    (driver : ∀ t, T≤t → w (t+p)=w t)
    (boundary : ∀ t, T≤t → X (t+p) 0=X t 0) :
    ∀ j t, T≤t → X (t+p) j=X t j := by
  let Clock (j : Nat) := ∀ t, T≤t → X (t+p) j=X t j
  have next : Clock 1 := by
    intro t late
    have a := solve_west (ex.1 (t+p))
    have b := solve_west (ex.1 t)
    rw [show t+p+1=t+1+p by omega,boundary (t+1) (by omega),boundary t late,driver t late] at a
    exact a.trans b.symm
  have pair (j : Nat) : Clock j ∧ Clock (j+1) := by
    induction j with
    | zero => exact ⟨boundary,next⟩
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      intro t late
      have a := solve_west (ex.2 (t+p) j)
      have b := solve_west (ex.2 t j)
      rw [show t+p+1=t+1+p by omega,ih.2 (t+1) (by omega),ih.2 t late,ih.1 t late] at a
      exact a.trans b.symm
  exact fun j => (pair j).1

private theorem pair_implies_white {w X} (ex : Evolves w X) (T j : Nat)
    (left : ∀ t, T≤t → X t j=false) (right : ∀ t, T≤t → X t (j+1)=false) :
    ∀ t, T≤t → w t=false := by
  induction j with
  | zero =>
    intro t late
    have e := ex.1 t
    rw [left (t+1) (by omega),right t late,left t late] at e
    cases hb : w t with
    | false => rfl
    | true => rw [hb] at e; exact Bool.noConfusion e
  | succ j ih =>
    apply ih _ left
    intro t late
    have e := ex.2 t j
    rw [left (t+1) (by omega),right t late,left t late] at e
    cases hb : X t j with
    | false => rfl
    | true => rw [hb] at e; exact Bool.noConfusion e

theorem erodes {w X} (ex : Evolves w X) (a n : Nat)
    (white : ∀ j, a≤j → j<a+n → X 0 j=false) (t j : Nat)
    (lo : a+t≤j) (hi : j+t<a+n) : X t j=false := by
  induction t generalizing j with
  | zero => exact white j lo hi
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [ex.2,ih (j+2) (by omega) (by omega),ih (j+1) (by omega) (by omega),
        ih j (by omega) (by omega)]
      rfl

private theorem from_cycle (v : Nat → Bool) (T p : Nat) (pos : 0<p)
    (clock : ∀ t, T≤t → v (t+p)=v t)
    (white : ∀ t, T≤t → t<T+p → v t=false) : ∀ t, T≤t → v t=false := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro late
    by_cases early : t<T+p
    · exact white t late early
    · have eq := clock (t-p) (by omega)
      rw [show t-p+p=t by omega] at eq
      exact eq.trans (ih (t-p) (by omega) (by omega))

private theorem west_white_persists {w X} (ex : Evolves w X) (t j : Nat)
    (west : X t (j+1)=false) (black : X t j=true) : X (t+1) j=true := by
  cases j with
  | zero => rw [ex.1,west,black]; rfl
  | succ j => rw [ex.2,west,black]; rfl

/-- Any common nonwhite clock gives a uniform finite upper bound on
the initial gaps, even for an arbitrary infinite initial western row. -/
theorem no_long_initial_gap {w X} (ex : Evolves w X) (T p : Nat) (two : 2≤p)
    (driver : ∀ t, T≤t → w (t+p)=w t)
    (boundary : ∀ t, T≤t → X (t+p) 0=X t 0)
    (black : ∃ t, T≤t ∧ w t=true) (a : Nat) :
    ∃ j, a≤j ∧ j<a+(2*(T+p)-1) ∧ X 0 j=true := by
  classical
  apply Classical.byContradiction
  intro no
  let n := 2*(T+p)-1
  let j := a+(T+p-2)
  have initial (i : Nat) (lo : a≤i) (hi : i<a+n) : X 0 i=false := by
    cases h : X 0 i with
    | false => rfl
    | true => exact False.elim (no ⟨i,lo,hi,h⟩)
  have pos : 0<p := by omega
  have clocks := column_clocks ex T p driver boundary
  have center (t : Nat) (ht : T≤t) : X t (j+1)=false := by
    apply from_cycle (fun s => X s (j+1)) T p pos (clocks (j+1)) _ t ht
    intro u _ early
    apply erodes ex a n initial
    · dsimp only [j]; omega
    · dsimp only [j,n]; omega
  have near_start : X T j=false := by
    apply erodes ex a n initial <;> dsimp only [j,n] <;> omega
  have near (t : Nat) (ht : T≤t) : X t j=false := by
    apply from_cycle (fun s => X s j) T p pos (clocks j) _ t ht
    intro u late early
    by_cases interior : u+1<T+p
    · apply erodes ex a n initial <;> dsimp only [j,n] <;> omega
    · have last : u+1=T+p := by omega
      cases e : X u j with
      | false => rfl
      | true =>
        have propagated := west_white_persists ex u j (center u late) e
        rw [last,clocks j T (Nat.le_refl _),near_start] at propagated
        contradiction
  obtain ⟨t,ht,on⟩ := black
  have off := pair_implies_white ex T j near center t ht
  rw [on] at off
  contradiction

private theorem multiply_clock (v : Nat → Bool) (T p : Nat)
    (clock : ∀ t, T≤t → v (t+p)=v t) (t k : Nat) (late : T≤t) : v (t+k*p)=v t := by
  induction k with
  | zero => simp only [Nat.zero_mul,Nat.add_zero]
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,clock (t+k*p) (by omega),ih]

/-- Unbounded initial white intervals force a nonperiodic boundary trace
for any eventually periodic input that is black at arbitrarily late times. -/
theorem nonperiodic_boundary {w X} (ex : Evolves w X)
    (gaps : ∀ n, ∃ a, ∀ j, a≤j → j<a+n → X 0 j=false)
    (clock : ∃ D p, 0<p ∧ ∀ t, D≤t → w (t+p)=w t)
    (black : ∀ T, ∃ t, T≤t ∧ w t=true) :
    ¬∃ B q, 0<q ∧ ∀ t, B≤t → X (t+q) 0=X t 0 := by
  obtain ⟨D,p,hp,driver⟩ := clock
  rintro ⟨B,q,hq,boundary⟩
  let T := max D B
  let r := (2*q)*p
  have hpq : 0<q*p := Nat.mul_pos hq hp
  have large : 2≤r := by dsimp only [r]; rw [Nat.mul_assoc]; omega
  have hD : D≤T := Nat.le_max_left _ _
  have hB : B≤T := Nat.le_max_right _ _
  have drv (t : Nat) (late : T≤t) : w (t+r)=w t :=
    multiply_clock w D p driver t (2*q) (by omega)
  have obs (t : Nat) (late : T≤t) : X (t+r) 0=X t 0 := by
    have eq : r=(2*p)*q := by
      dsimp only [r]
      rw [Nat.mul_assoc,Nat.mul_comm q p,←Nat.mul_assoc]
    rw [eq]
    exact multiply_clock (fun u => X u 0) B q boundary t (2*p) (by omega)
  obtain ⟨a,white⟩ := gaps (2*(T+r)-1)
  obtain ⟨j,lo,hi,on⟩ := no_long_initial_gap ex T r large drv obs (black T) a
  rw [white j lo hi] at on
  contradiction

#print axioms nonperiodic_boundary
#print axioms erodes
#print axioms column_clocks
#print axioms no_long_initial_gap
end W51.ForcedGaps
