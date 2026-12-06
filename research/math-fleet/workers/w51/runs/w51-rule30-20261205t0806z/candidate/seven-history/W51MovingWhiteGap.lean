import W51ForcedGaps
import W51WhiteWallInteger

/-! A black edge advances into a sufficiently long initial white gap
at unit speed. A common clock for the driver and the observed western
boundary would repeat every western column, contradicting this moving
edge. The argument applies also to a permanently white driver. -/
namespace W51.MovingWhiteGap
open W51.ForcedHalf

private theorem front {w X} (ex : Evolves w X) (a Q : Nat) (on : X 0 a=true)
    (space : ∀ j, a<j → j≤a+2*Q → X 0 j=false) (t : Nat) (early : t≤Q) :
    X t (a+t)=true := by
  have clear (j : Nat) (lo : a+1≤j) (hi : j<a+1+2*Q) : X 0 j=false :=
    space j (by omega) (by omega)
  induction t with
  | zero => exact on
  | succ t ih =>
    have next : X t (a+t+1)=false :=
      W51.ForcedGaps.erodes ex (a+1) (2*Q) clear t _ (by omega) (by omega)
    have far : X t (a+t+2)=false :=
      W51.ForcedGaps.erodes ex (a+1) (2*Q) clear t _ (by omega) (by omega)
    have eq := ex.2 t (a+t)
    rw [far,next,ih (by omega)] at eq
    exact eq

theorem obstructs {w X} (ex : Evolves w X) (T p a : Nat) (positive : 0<p)
    (driver : ∀ t, T≤t → w (t+p)=w t) (on : X 0 a=true)
    (space : ∀ j, a<j → j≤a+2*(T+p) → X 0 j=false) :
    ¬∀ t, T≤t → X (t+p) 0=X t 0 := by
  intro boundary
  let Q := T+p
  have clear (j : Nat) (lo : a+1≤j) (hi : j<a+1+2*Q) : X 0 j=false :=
    space j (by omega) (by dsimp only [Q] at hi; omega)
  have before : X T (a+Q)=false :=
    W51.ForcedGaps.erodes ex (a+1) (2*Q) clear T _ (by dsimp only [Q]; omega) (by dsimp only [Q]; omega)
  have after : X (T+p) (a+Q)=true := front ex a Q on space Q (Nat.le_refl _)
  have eq := W51.ForcedGaps.column_clocks ex T p driver boundary (a+Q) T (Nat.le_refl _)
  rw [before,after] at eq
  contradiction

private theorem last_before (u : Nat → Bool) (limit : Nat)
    (existsBlack : ∃ j, j<limit ∧ u j=true) :
    ∃ a, a<limit ∧ u a=true ∧ ∀ i, a<i → i<limit → u i=false := by
  induction limit with
  | zero => obtain ⟨j,h,_⟩ := existsBlack; omega
  | succ limit ih =>
    cases hb : u limit with
    | true => exact ⟨limit,by omega,hb,fun i lo hi => by omega⟩
    | false =>
      obtain ⟨j,hj,on⟩ := existsBlack
      have small : j<limit := by
        apply Decidable.by_contra
        intro outside
        have e : j=limit := by omega
        rw [e,hb] at on
        contradiction
      obtain ⟨a,ha,black,rest⟩ := ih ⟨j,small,on⟩
      refine ⟨a,by omega,black,?_⟩
      intro i lo hi
      by_cases earlier : i<limit
      · exact rest i lo earlier
      · have e : i=limit := by omega
        rw [e,hb]

theorem edge_before_gap (u : Nat → Bool) (on : ∃ j, u j=true)
    (gaps : ∀ n, ∃ a, ∀ j, a≤j → j<a+n → u j=false) (n : Nat) :
    ∃ a, u a=true ∧ ∀ j, a<j → j≤a+n → u j=false := by
  obtain ⟨b,black⟩ := on
  obtain ⟨start,white⟩ := gaps (b+n+1)
  have earlier : b<start := by
    apply Decidable.by_contra
    intro late
    have bad := white b (by omega) (by omega)
    rw [black] at bad
    contradiction
  obtain ⟨a,small,atBlack,between⟩ := last_before u start ⟨b,earlier,black⟩
  refine ⟨a,atBlack,?_⟩
  intro j lo hi
  by_cases before : j<start
  · exact between j lo before
  · exact white j (by omega) (by omega)

theorem no_common_clock {w X} (ex : Evolves w X) (on : ∃ j, X 0 j=true)
    (gaps : ∀ n, ∃ a, ∀ j, a≤j → j<a+n → X 0 j=false)
    (T p : Nat) (positive : 0<p) (driver : ∀ t, T≤t → w (t+p)=w t) :
    ¬∀ t, T≤t → X (t+p) 0=X t 0 := by
  obtain ⟨a,black,space⟩ := edge_before_gap (X 0) on gaps (2*(T+p))
  exact obstructs ex T p a positive driver black space

/-- The parity sequence of every positive seed of the white-wall
integer map is unconditionally not eventually periodic. -/
theorem nonperiodic_parity (n : Nat) (positive : 0<n) :
    ¬∃ T p, 0<p ∧ ∀ t, T≤t → W51.WhiteWallInteger.orbit n (t+p)%2=
      W51.WhiteWallInteger.orbit n t%2 := by
  rintro ⟨T,p,hp,same⟩
  let X := W51.WhiteWallInteger.western n
  obtain ⟨ex,K,fin⟩ := W51.WhiteWallInteger.integer_half n
  have on : ∃ j, X 0 j=true := ⟨n.log2,Nat.testBit_log2 (Nat.ne_of_gt positive)⟩
  have gaps (m : Nat) : ∃ a, ∀ j, a≤j → j<a+m → X 0 j=false :=
    ⟨K,fun j lo _ => fin j lo⟩
  apply no_common_clock ex on gaps T p hp (fun _ _ => rfl)
  intro t late
  change (W51.WhiteWallInteger.orbit n (t+p)).testBit 0=(W51.WhiteWallInteger.orbit n t).testBit 0
  rw [Nat.testBit_zero,Nat.testBit_zero,same t late]

#print axioms obstructs
#print axioms edge_before_gap
#print axioms no_common_clock
#print axioms nonperiodic_parity
end W51.MovingWhiteGap
