import W51PhaseRecognition
import W51PhysicalComplexity
import W51PhaseGrowth

/-! Spatial observations identify actual center-clock phases. This removes
the external phase labels from the phase-wise recurrent diversity bound. -/

namespace W51.PhysicalClockWindows
open W51.ClockRecognition W51.PhaseWindow W51.GateLanguage W51.RecurringFork W51.StrobedStrip

/-- The actual row at coordinates -L through d, in spatial order. -/
def spatial (s : Nat → Int → Bool) (t L d : Nat) : Nat :=
  pack (fun j => s t ((j : Int)-(L : Int))) (L+1+d)

private theorem point (s : Nat → Int → Bool) (t u L d : Nat)
    (eq : spatial s t L d=spatial s u L d) (x : Int) (left : -(L : Int)≤x) (right : x≤(d : Int)) :
    s t x=s u x := by
  let i := (x+(L : Int)).toNat
  have lift : (i : Int)=x+(L : Int) := Int.toNat_of_nonneg (by omega)
  have seen := (pack_ext _ _ _).mp eq i (by omega)
  change s t ((i : Int)-(L : Int))=s u ((i : Int)-(L : Int)) at seen
  simpa only [show (i : Int)-(L : Int)=x by omega] using seen

private theorem local_cone (s : Nat → Int → Bool) (update : W51.Word13.Evolves s)
    (t u n : Nat) (x : Int)
    (old : ∀ y : Int, x-(n : Int)≤y → y≤x+(n : Int) → s t y=s u y) :
    s (t+n) x=s (u+n) x := by
  induction n generalizing x with
  | zero => exact old x (by omega) (by omega)
  | succ n ih =>
    have a := ih (x-1) (fun y l r => old y (by omega) (by omega))
    have b := ih x (fun y l r => old y (by omega) (by omega))
    have c := ih (x+1) (fun y l r => old y (by omega) (by omega))
    change s ((t+n)+1) x=s ((u+n)+1) x
    rw [update (t+n) x,update (u+n) x,a,b,c]

private theorem reduce (s : Nat → Int → Bool) (N p : Nat) (clock : Repeats (fun t => s t 0) N p)
    (r j v : Nat) : s (N+(r+p*v)+j) 0=s (N+r+j) 0 := by
  induction v with
  | zero => simp
  | succ v ih =>
    have h := clock (N+(r+p*v)+j) (by omega)
    have idx : N+(r+p*(v+1))+j=(N+(r+p*v)+j)+p := by rw [Nat.mul_succ]; omega
    exact (congrArg (fun t => s t 0) idx).trans (h.trans ih)

/-- Equality of actual windows implies the same clock phase and the same
eastern prefix. The phase itself can be reconstructed from the light cone. -/
theorem decodes (s : Nat → Int → Bool) (update : W51.Word13.Evolves s)
    (N p L d : Nat) (clock : Repeats (fun t => s t 0) N p)
    (resolves : Distinguishes (fun t => s t 0) N p L) (wide : L≤d)
    (r q : Fin p) (t u : Nat)
    (eq : spatial s (N+(r.val+p*t)) L d=spatial s (N+(q.val+p*u)) L d) :
    r=q ∧ window s (N+(r.val+p*t)) d=window s (N+(q.val+p*u)) d := by
  constructor
  · apply resolves r q
    intro j hj
    have h := local_cone s update _ _ j 0 (fun y l m => point s _ _ L d eq y (by omega) (by omega))
    exact (reduce s N p clock r.val j t).symm.trans (h.trans (reduce s N p clock q.val j u))
  · apply (pack_ext _ _ _).mpr
    intro i hi
    exact point s _ _ L d eq ((i+1 : Nat) : Int) (by omega) (by omega)

/-- If L center lags identify the phases, then p(k+1) distinct physical
windows, from cell -L through pk, recur arbitrarily late. Each witness
is a genuine row window, and its sightings belong to the indicated phase. -/
theorem diverse (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : W51.Word13.Evolves s) (N p L k : Nat) (hp : 0<p)
    (clock : Repeats (fun t => s t 0) N p) (resolves : Distinguishes (fun t => s t 0) N p L)
    (wide : L≤p*k) :
    ∃ f : Fin p → Fin (k+1) → Nat,
      (∀ r q i j, f r i=f q j → r=q ∧ i=j) ∧
      ∀ r i, Seen (fun t => spatial s (N+(r.val+p*t)) L (p*k)) (f r i) := by
  classical
  let d := p*k
  let time (r : Fin p) (t : Nat) := N+(r.val+p*t)
  have provide (r : Fin p) := phase_diversity s start update N p hp clock r.val r.isLt k
  let word (r : Fin p) := Classical.choose (provide r)
  have info (r : Fin p) := Classical.choose_spec (provide r)
  have lift (r : Fin p) (i : Fin (k+1)) :
      ∃ v, ∀ T, ∃ t, T≤t ∧ window s (time r t) d=word r i ∧ spatial s (time r t) L d=v := by
    let P (T v : Nat) := ∃ t, T≤t ∧ window s (time r t) d=word r i ∧ spatial s (time r t) L d=v
    have down (t u v : Nat) (le : t≤u) (h : P u v) : P t v := by
      obtain ⟨a,h,seen,physical⟩ := h
      exact ⟨a,by omega,seen,physical⟩
    have some_ (T : Nat) : ∃ v, v<2^(L+1+d) ∧ P T v := by
      obtain ⟨a,late,seen⟩ := (info r).2 i T
      exact ⟨spatial s (time r a) L d,pack_bound _ _,a,late,seen,rfl⟩
    obtain ⟨v,_,h⟩ := finite_choice _ P down some_
    exact ⟨v,h⟩
  let f (r : Fin p) (i : Fin (k+1)) := Classical.choose (lift r i)
  have sight (r : Fin p) (i : Fin (k+1)) := Classical.choose_spec (lift r i)
  refine ⟨f,?_,?_⟩
  · intro r q i j e
    obtain ⟨a,_,ax,ay⟩ := sight r i 0
    obtain ⟨b,_,bx,by_⟩ := sight q j 0
    obtain ⟨rq,same⟩ := decodes s update N p L d clock resolves wide r q a b (ay.trans (e.trans by_.symm))
    subst q
    exact ⟨rfl,(info r).1 i j (ax.symm.trans (same.trans bx))⟩
  · intro r i T
    obtain ⟨a,h,_,e⟩ := sight r i T
    exact ⟨a,h,e⟩

/-- For a least period p≥2 and k≥1, actual windows of width
p(k+1)-1 have at least p(k+1) distinct recurrent values at that fixed position. -/
theorem least_clock_diversity (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : W51.Word13.Evolves s) (N p k : Nat) (hp : 2≤p) (hk : 0<k)
    (clock : Repeats (fun t => s t 0) N p) (least : ∀ q, 0<q → q<p → ¬ Repeats (fun t => s t 0) N q) :
    ∃ f : Fin p → Fin (k+1) → Nat, (∀ r q i j, f r i=f q j → r=q ∧ i=j) ∧
      ∀ r i, Seen (fun t => spatial s (N+(r.val+p*t)) (p-2) (p*k)) (f r i) := by
  have enough : p≤p*k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hk
  exact diverse s start update N p (p-2) k (by omega) clock (least_clock _ N p hp clock least) (by omega)

private theorem choose_rank (P : Nat → Prop) (limit : Nat) (i : Nat)
    (small : i<W51.SpatialComplexity.count P limit) :
    ∃ w, w<limit ∧ P w ∧ W51.SpatialComplexity.count P w=i := by
  classical
  induction limit with
  | zero => change i<0 at small; omega
  | succ limit ih =>
    rw [W51.SpatialComplexity.count] at small
    by_cases prev : i<W51.SpatialComplexity.count P limit
    · obtain ⟨w,h,q,e⟩ := ih prev
      exact ⟨w,by omega,q,e⟩
    · by_cases here : P limit
      · rw [if_pos here] at small
        exact ⟨limit,by omega,here,by omega⟩
      · rw [if_neg here] at small
        omega

private theorem stamp_equal (s : Nat → Int → Bool) (N p t u : Nat)
    (phase : t%p=u%p) (d : Nat)
    (bits : ∀ i, i<d → s (N+t) ((i+1 : Nat) : Int)=s (N+u) ((i+1 : Nat) : Int)) :
    W51.SpatialComplexity.stamp s N p t d=W51.SpatialComplexity.stamp s N p u d := by
  induction d with
  | zero => exact phase
  | succ d ih =>
    rw [W51.SpatialComplexity.stamp,W51.SpatialComplexity.stamp,ih (fun i hi => bits i (by omega)),bits d (by omega)]

private theorem recover_stamp (s : Nat → Int → Bool) (update : W51.Word13.Evolves s)
    (N p L d : Nat) (hp : 0<p) (clock : Repeats (fun t => s t 0) N p)
    (resolves : Distinguishes (fun t => s t 0) N p L) (wide : L≤d) (t u : Nat)
    (eq : spatial s (N+t) L d=spatial s (N+u) L d) :
    W51.SpatialComplexity.stamp s N p t d=W51.SpatialComplexity.stamp s N p u d := by
  let r : Fin p := ⟨t%p,Nat.mod_lt _ hp⟩
  let q : Fin p := ⟨u%p,Nat.mod_lt _ hp⟩
  have a : r.val+p*(t/p)=t := Nat.mod_add_div t p
  have b : q.val+p*(u/p)=u := Nat.mod_add_div u p
  have lifted : spatial s (N+(r.val+p*(t/p))) L d=spatial s (N+(q.val+p*(u/p))) L d := by
    rw [a,b]; exact eq
  obtain ⟨phase,east⟩ := decodes s update N p L d clock resolves wide r q (t/p) (u/p) lifted
  rw [a,b] at east
  exact stamp_equal s N p t u (congrArg (fun v : Fin p => v.val) phase) d ((pack_ext _ _ _).mp east)

/-- For every eastern extent d≥L, at least p+d actual physical windows
recur arbitrarily late. Their values contain only the row bits. -/
theorem every_width (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : W51.Word13.Evolves s) (N p L d : Nat) (hp : 0<p)
    (clock : Repeats (fun t => s t 0) N p) (resolves : Distinguishes (fun t => s t 0) N p L)
    (wide : L≤d) :
    ∃ f : Fin (p+d) → Nat, (∀ i j, f i=f j → i=j) ∧
      ∀ i, Seen (fun t => spatial s (N+t) L d) (f i) := by
  classical
  let P := W51.SpatialComplexity.recurrent s N p d
  have lower := W51.SpatialComplexity.physical_lower_bound s start update N p hp clock d
  have ranked (i : Fin (p+d)) := choose_rank P (p*2^d) i.val (Nat.lt_of_lt_of_le i.isLt lower)
  let w (i : Fin (p+d)) := Classical.choose (ranked i)
  have info (i : Fin (p+d)) := Classical.choose_spec (ranked i)
  let v (t : Nat) := spatial s (N+t) L d
  let code (t : Nat) := W51.SpatialComplexity.stamp s N p t d
  have lift (i : Fin (p+d)) : ∃ a, ∀ T, ∃ t, T≤t ∧ code t=w i ∧ v t=a := by
    let Q (T a : Nat) := ∃ t, T≤t ∧ code t=w i ∧ v t=a
    have down (t u a : Nat) (le : t≤u) (h : Q u a) : Q t a := by
      obtain ⟨m,late,x,y⟩ := h
      exact ⟨m,by omega,x,y⟩
    have some_ (T : Nat) : ∃ a, a<2^(L+1+d) ∧ Q T a := by
      obtain ⟨t,h,hit⟩ := (info i).2.1 T
      exact ⟨v t,pack_bound _ _,t,h,hit,rfl⟩
    obtain ⟨a,_,h⟩ := finite_choice _ Q down some_
    exact ⟨a,h⟩
  let f (i : Fin (p+d)) := Classical.choose (lift i)
  have sight (i : Fin (p+d)) := Classical.choose_spec (lift i)
  refine ⟨f,?_,?_⟩
  · intro i j e
    obtain ⟨t,_,tx,ty⟩ := sight i 0
    obtain ⟨u,_,ux,uy⟩ := sight j 0
    have same := recover_stamp s update N p L d hp clock resolves wide t u (ty.trans (e.trans uy.symm))
    have tags : w i=w j := tx.symm.trans (same.trans ux)
    apply Fin.ext
    exact (info i).2.2.symm.trans ((congrArg (W51.SpatialComplexity.count P) tags).trans (info j).2.2)
  · intro i T
    obtain ⟨t,h,_,e⟩ := sight i T
    exact ⟨t,h,e⟩

/-- A least clock p≥2 would force at least n+1 distinct recurrent words
at the fixed spatial anchor 2-p, for every width n≥2p-3. -/
theorem least_clock_every_width (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : W51.Word13.Evolves s) (N p n : Nat) (hp : 2≤p) (large : 2*p-3≤n)
    (clock : Repeats (fun t => s t 0) N p) (least : ∀ q, 0<q → q<p → ¬ Repeats (fun t => s t 0) N q) :
    ∃ f : Fin (n+1) → Nat, (∀ i j, f i=f j → i=j) ∧
      ∀ i, Seen (fun t => pack (fun u => s (N+t) ((u : Int)-((p-2 : Nat) : Int))) n) (f i) := by
  let d := n-(p-1)
  have extent : p-2≤d := by dsimp [d]; omega
  have size : p+d=n+1 := by dsimp [d]; omega
  have width : p-2+1+d=n := by dsimp [d]; omega
  have h := every_width s start update N p (p-2) d (by omega) clock (least_clock _ N p hp clock least) extent
  obtain ⟨f,inject,seen⟩ := h
  let index (i : Fin (n+1)) : Fin (p+d) := ⟨i.val,by rw [size]; exact i.isLt⟩
  refine ⟨fun i => f (index i),?_,?_⟩
  · intro i j equal
    exact Fin.ext (congrArg (fun v : Fin (p+d) => v.val) (inject (index i) (index j) equal))
  · intro i
    simpa only [spatial,width] using seen (index i)

#print axioms every_width
#print axioms least_clock_every_width
#print axioms spatial
#print axioms decodes
#print axioms diverse
#print axioms least_clock_diversity
end W51.PhysicalClockWindows
