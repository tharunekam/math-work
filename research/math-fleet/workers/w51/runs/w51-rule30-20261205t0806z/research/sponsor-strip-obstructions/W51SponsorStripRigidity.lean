import W51SponsorStripTorus

/-! Temporally periodic right backgrounds form a finite set of spatial
cycles. In particular one right neighbor on the white wall phases determines
the whole right background. This gives a necessary uniqueness condition
for *every* positive-width cyclic strip certificate. -/
namespace W51.SponsorStripRigidity

open Ruliology.CellularAutomata
open Rule30Jen Rule30StripCertificates
open W51.SponsorStripTorus

private theorem repeated_value (N : Nat) (f : Nat → Nat) (bounded : ∀ i, f i < N) :
    ∃ i j, i<j ∧ f i=f j := by
  classical
  induction N generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (bounded 0))
  | succ n ih =>
    by_cases low : ∀ i, f i<n
    · exact ih f low
    · have hit : ∃ i, f i=n := by
        by_contra none
        apply low
        intro i
        have hi := bounded i
        by_contra big
        exact none ⟨i,by omega⟩
      obtain ⟨i,hi⟩ := hit
      by_cases twice : ∃ j, i<j ∧ f j=n
      · obtain ⟨j,order,hj⟩ := twice
        exact ⟨i,j,order,hi.trans hj.symm⟩
      · have tail : ∀ t, f (i+1+t)<n := by
          intro t
          have bound := bounded (i+1+t)
          by_contra big
          exact twice ⟨i+1+t,by omega,by omega⟩
        obtain ⟨a,b,lt,eq⟩ := ih (fun t => f (i+1+t)) tail
        exact ⟨i+1+a,i+1+b,by omega,eq⟩

private def back {α : Type} (F : α → α) : Nat → α → α
  | 0, a => a
  | n+1, a => back F n (F a)

private theorem back_add {α : Type} (F : α → α) (u v : Nat) (x : α) :
    back F (u+v) x = back F u (back F v x) := by
  induction v generalizing x with
  | zero => rfl
  | succ v ih => exact ih (F x)

private theorem pull {α : Type} (F : α → α) (x : Nat → α)
    (edge : ∀ i, F (x (i+1))=x i) (n i : Nat) :
    back F n (x (i+n)) = x i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change back F n (F (x ((i+n)+1)))=x i
    rw [edge,ih]

/-- A deterministic predecessor is injective on two jointly recurrent full
right paths. The witness is a spatial repeat, at arbitrary distance. -/
private theorem back_injective {α : Type} (F : α → α) (x y : Nat → α)
    (xe : ∀ i, F (x (i+1))=x i) (ye : ∀ i, F (y (i+1))=y i)
    (repeats : ∃ i j, i<j ∧ x i=x j ∧ y i=y j)
    (meet : F (x 0)=F (y 0)) : x 0=y 0 := by
  obtain ⟨i,j,order,xr,yr⟩ := repeats
  let d := j-i
  have pos : 0<d := by dsimp [d]; omega
  have total : i+d=j := by dsimp [d]; omega
  have periodic (z : Nat → α) (edge : ∀ n,F (z (n+1))=z n) (rep : z i=z j) :
      back F d (z 0)=z 0 := by
    have now : back F i (z i)=z 0 := by simpa using pull F z edge i 0
    have thenAt := pull F z edge d i
    rw [total,←rep] at thenAt
    calc
      back F d (z 0) = back F d (back F i (z i)) := congrArg (back F d) now.symm
      _ = back F (d+i) (z i) := (back_add F d i _).symm
      _ = back F (i+d) (z i) := by rw [Nat.add_comm d i]
      _ = back F i (back F d (z i)) := back_add F i d _
      _ = z 0 := by rw [thenAt,now]
  have h : back F d (x 0)=back F d (y 0) := by
    obtain ⟨k,hk⟩ : ∃ k, d=k+1 := ⟨d-1,by omega⟩
    rw [hk]
    exact congrArg (back F k) meet
  exact (periodic x xe xr).symm.trans (h.trans (periodic y ye yr))

private abbrev Pair (p : Nat) := (Fin p → Bool) × (Fin p → Bool)

private def atPair {w : List Bool} (g : Background w) (j : Nat) : Pair w.length :=
  (fun t => g.bit t.val j, fun t => g.bit t.val (j+1))

private def previous (p : Nat) (positive : 0<p) (s : Pair p) : Pair p :=
  (fun t => (s.1 ⟨(t.val+1)%p,Nat.mod_lt _ positive⟩) != (s.1 t || s.2 t), s.1)

private theorem wrap {w : List Bool} (g : Background w) (t : Fin w.length) (j : Nat) :
    g.bit ((t.val+1)%w.length) j = g.bit (t.val+1) j := by
  by_cases inside : t.val+1 < w.length
  · rw [Nat.mod_eq_of_lt inside]
  · have e : t.val+1=w.length := by have := t.isLt; omega
    rw [e,Nat.mod_self]
    simpa only [Nat.zero_add] using (g.period 0 j).symm

private theorem predecessor {w : List Bool} (g : Background w) (positive : 0<w.length) (j : Nat) :
    previous w.length positive (atPair g (j+1)) = atPair g j := by
  apply Prod.ext
  · funext t
    change (g.bit ((t.val+1)%w.length) (j+1) !=
      (g.bit t.val (j+1) || g.bit t.val (j+2))) = g.bit t.val j
    rw [wrap, g.step]
    cases g.bit t.val j <;> cases g.bit t.val (j+1) <;> cases g.bit t.val (j+2) <;> rfl
  · rfl

private def sample {w : List Bool} (g h : Background w) (j n : Nat) : Bool :=
  if n<w.length then g.bit n j
  else if n<2*w.length then g.bit (n-w.length) (j+1)
  else if n<3*w.length then h.bit (n-2*w.length) j
  else h.bit (n-3*w.length) (j+1)

private theorem decode {w : List Bool} (g h : Background w) {j k : Nat}
    (same : pack (sample g h j) (4*w.length) = pack (sample g h k) (4*w.length)) :
    atPair g j = atPair g k ∧ atPair h j = atPair h k := by
  have bit (n : Nat) (small : n<4*w.length) : sample g h j n = sample g h k n := by
    have eq := congrArg (fun x : Nat => x.testBit n) same
    simpa only [pack_bit,decide_eq_true small,Bool.true_and] using eq
  constructor
  · apply Prod.ext
    · funext t
      have lt := t.isLt
      simpa only [sample,if_pos lt] using bit t.val (by omega)
    · funext t
      have lt := t.isLt
      have lo : ¬w.length+t.val<w.length := by omega
      have hi : w.length+t.val<2*w.length := by omega
      simpa only [sample,if_neg lo,if_pos hi,show w.length+t.val-w.length=t.val by omega]
        using bit (w.length+t.val) (by omega)
  · apply Prod.ext
    · funext t
      have lt := t.isLt
      have lo : ¬2*w.length+t.val<w.length := by omega
      have mid : ¬2*w.length+t.val<2*w.length := by omega
      have hi : 2*w.length+t.val<3*w.length := by omega
      simpa only [sample,if_neg lo,if_neg mid,if_pos hi,show 2*w.length+t.val-2*w.length=t.val by omega]
        using bit (2*w.length+t.val) (by omega)
    · funext t
      have lt := t.isLt
      have lo : ¬3*w.length+t.val<w.length := by omega
      have mid : ¬3*w.length+t.val<2*w.length := by omega
      have hi : ¬3*w.length+t.val<3*w.length := by omega
      simpa only [sample,if_neg lo,if_neg mid,if_neg hi,show 3*w.length+t.val-3*w.length=t.val by omega]
        using bit (3*w.length+t.val) (by omega)

private theorem recurrent_inj {w : List Bool} (g h : Background w) (positive : 0<w.length) (j : Nat)
    (meet : previous w.length positive (atPair g j) = previous w.length positive (atPair h j)) :
    atPair g j = atPair h j := by
  obtain ⟨i,k,lt,same⟩ := repeated_value (2^(4*w.length))
    (fun n => pack (sample g h (j+n)) (4*w.length)) (fun _ => pack_lt _ _)
  have recurrence := decode g h same
  exact back_injective (previous w.length positive) (fun n => atPair g (j+n)) (fun n => atPair h (j+n))
    (fun n => by simpa only [Nat.add_assoc] using predecessor g positive (j+n))
    (fun n => by simpa only [Nat.add_assoc] using predecessor h positive (j+n))
    ⟨i,k,lt,recurrence.1,recurrence.2⟩ meet

private theorem periods {w : List Bool} (g : Background w) (n t i : Nat) :
    g.bit (t+n*w.length) i = g.bit t i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,g.period,ih]

private theorem reduced {w : List Bool} (g : Background w) (t i : Nat) :
    g.bit t i = g.bit (t%w.length) i := by
  have eq := periods g (t/w.length) (t%w.length) i
  rwa [Nat.mul_comm (t/w.length) w.length,Nat.mod_add_div] at eq

/-- The temporal values of the first right cell at the white wall phases
determine a temporally periodic right half-plane at every space-time point. -/
theorem background_rigidity {w : List Bool} (positive : 0<w.length) (g h : Background w)
    (whites : ∀ i, i<w.length → w.getD i false=false → g.bit i 1 = h.bit i 1) :
    ∀ t j, g.bit t j = h.bit t j := by
  have wallEq (t : Fin w.length) : g.bit t.val 0 = h.bit t.val 0 :=
    (g.wall t.val t.isLt).trans (h.wall t.val t.isLt).symm
  have masked (t : Fin w.length) :
      (g.bit t.val 0 || g.bit t.val 1) = (h.bit t.val 0 || h.bit t.val 1) := by
    rw [g.wall t.val t.isLt,h.wall t.val t.isLt]
    cases bit : w.getD t.val false with
    | false => exact whites t.val t.isLt bit
    | true => rfl
  have meet : previous w.length positive (atPair g 0) = previous w.length positive (atPair h 0) := by
    apply Prod.ext
    · funext t
      change (g.bit ((t.val+1)%w.length) 0 != (g.bit t.val 0 || g.bit t.val 1)) =
        (h.bit ((t.val+1)%w.length) 0 != (h.bit t.val 0 || h.bit t.val 1))
      rw [wallEq ⟨(t.val+1)%w.length, Nat.mod_lt _ positive⟩,masked]
    · funext t
      exact wallEq t
  have all (j : Nat) : atPair g j = atPair h j := by
    induction j with
    | zero => exact recurrent_inj g h positive 0 meet
    | succ j ih =>
      apply recurrent_inj g h positive (j+1)
      rw [predecessor g positive,predecessor h positive,ih]
  intro t j
  rw [reduced g t j,reduced h t j]
  exact congrFun (congrArg Prod.fst (all j)) ⟨t%w.length,Nat.mod_lt _ positive⟩


/-- Temporal periodicity throughout a right half-plane forces pure spatial
periodicity all the way up to the wall. No removal of an initial spatial
segment is needed. -/
theorem spatial_period_of_background {w : List Bool} (positive : 0<w.length) (g : Background w) :
    ∃ d, 0<d ∧ ∀ t j, g.bit t (j+d) = g.bit t j := by
  obtain ⟨i,k,order,matchCode⟩ := repeated_value (2^(4*w.length))
    (fun j => pack (sample g g j) (4*w.length)) (fun _ => pack_lt _ _)
  have repeated := (decode g g matchCode).1
  let d := k-i
  have pos : 0<d := by dsimp [d]; omega
  have endp : d+i=k := by dsimp [d]; omega
  have shifted := pull (previous w.length positive) (atPair g) (predecessor g positive) i d
  have origin := pull (previous w.length positive) (atPair g) (predecessor g positive) i 0
  rw [endp,←repeated] at shifted
  simp only [Nat.zero_add] at origin
  have eqPair : atPair g d=atPair g 0 := shifted.symm.trans origin
  let h : Background w := {
    bit := fun t j => g.bit t (d+j)
    step := fun t j => by simpa only [Nat.add_assoc] using g.step t (d+j)
    period := fun t j => g.period t (d+j)
    wall := fun t hi => (congrFun (congrArg Prod.fst eqPair) ⟨t,hi⟩).trans (g.wall t hi) }
  have whites (t : Nat) (hi : t<w.length) (_ : w.getD t false=false) : h.bit t 1 = g.bit t 1 :=
    congrFun (congrArg Prod.snd eqPair) ⟨t,hi⟩
  have all := background_rigidity positive h g whites
  refine ⟨d,pos,fun t j => ?_⟩
  simpa only [h,Nat.add_comm d j] using all t j

/-- Two distinct temporally periodic extensions of the same nonempty wall
rule out every cyclic strip certificate, even on every positive power. -/
theorem nonunique_backgrounds_obstruct {w : List Bool} (positive : 0<w.length) (g h : Background w)
    (distinct : ∃ t j, g.bit t j ≠ h.bit t j) (n K m : Nat) (width : 0<K) :
    stripCert (repeatWord w (n+1)) K m = false := by
  classical
  have witness : ∃ i, i<w.length ∧ w.getD i false=false ∧ g.bit i 1 ≠ h.bit i 1 := by
    by_contra none
    have eq := background_rigidity positive g h (fun i hi white => by
      by_contra different
      exact none ⟨i,hi,white,different⟩)
    obtain ⟨t,j,different⟩ := distinct
    exact different (eq t j)
  obtain ⟨i,hi,white,different⟩ := witness
  exact two_backgrounds_all_powers g h i hi white different n K m width

/-- A successful strip certificate permits at most one temporally periodic
right background for its original nonempty word. -/
theorem unique_of_certificate {w : List Bool} (positive : 0<w.length) (n K m : Nat) (width : 0<K)
    (accepted : stripCert (repeatWord w (n+1)) K m=true) (g h : Background w) :
    ∀ t j, g.bit t j = h.bit t j := by
  classical
  intro t j
  by_contra difference
  have rejected := nonunique_backgrounds_obstruct positive g h ⟨t,j,difference⟩ n K m width
  rw [accepted] at rejected
  contradiction

#print axioms spatial_period_of_background
#print axioms unique_of_certificate
#print axioms background_rigidity
#print axioms nonunique_backgrounds_obstruct
end W51.SponsorStripRigidity
