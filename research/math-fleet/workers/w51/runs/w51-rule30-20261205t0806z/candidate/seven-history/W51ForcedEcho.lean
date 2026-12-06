import W51WhiteWallInteger
import W51InitialValuation

/-! A finite pair of driver and boundary observations recovers a
western row prefix. A finite row with a black western edge therefore
has a quantitative two-column nonrepetition bound for any driver.
With a white wall this bounds the first parity discrepancy of two
integer iterates. Alternating finite seeds attain the bound. -/
namespace W51.PairEcho
open W51.ForcedHalf W51.WhiteWallInteger

private def eastern (w : Nat → Bool) (X : Nat → Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => w t
  | j+1 => X t j

private theorem recover {w X} (ex : Evolves w X) (t j : Nat) :
    X t (j+1)=xor (X (t+1) j) (X t j || eastern w X t j) := by
  have invert (a b c : Bool) (eq : a=xor b c) : b=xor a c := by
    cases a <;> cases b <;> cases c <;> simp_all
  cases j with
  | zero => exact invert _ _ _ (ex.1 t)
  | succ j => exact invert _ _ _ (ex.2 t j)

/-- The final driver value is unnecessary. Recovering D+1 western
bits takes D+1 boundary readings and D driver readings. -/
theorem finite_readout {w v X Y} (ex : Evolves w X) (ey : Evolves v Y) (T U D : Nat)
    (input : ∀ i, i<D → w (T+i)=v (U+i))
    (output : ∀ i, i≤D → X (T+i) 0=Y (U+i) 0) :
    ∀ j, j≤D → X T j=Y U j := by
  have strip (j : Nat) : ∀ i, i+j≤D →
      X (T+i) j=Y (U+i) j ∧
      (i+j<D → eastern w X (T+i) j=eastern v Y (U+i) j) := by
    induction j with
    | zero => exact fun i hi => ⟨output i (by omega),fun h => input i (by omega)⟩
    | succ j ih =>
      intro i small
      obtain ⟨here,back⟩ := ih i (by omega)
      have next := (ih (i+1) (by omega)).1
      refine ⟨?_,fun _ => here⟩
      rw [recover ex (T+i) j,recover ey (U+i) j,here,back (by omega),
        show T+i+1=T+(i+1) by omega,show U+i+1=U+(i+1) by omega,next]
  exact fun j hj => (strip j 0 (by omega)).1

/-- A black westernmost cell advances exactly one location every tick
under every driver, including a permanently white one. -/
theorem advancing_edge {w X} (ex : Evolves w X) (H : Nat) (on : X 0 H=true)
    (outside : ∀ j, H<j → X 0 j=false) (t : Nat) :
    X t (H+t)=true ∧ ∀ j, H+t<j → X t j=false := by
  have empty := W51.ForcedTail.finite_at ex (H+1) (fun j hj => outside j (by omega))
  have black : X t (H+t)=true := by
    induction t with
    | zero => exact on
    | succ t ih =>
      have eq := ex.2 t (H+t)
      rw [empty t (H+t+2) (by omega),empty t (H+t+1) (by omega),ih] at eq
      exact eq
  exact ⟨black,fun j hj => empty t j (by omega)⟩

theorem pair_defect {w X} (ex : Evolves w X) (H : Nat) (on : X 0 H=true)
    (outside : ∀ j, H<j → X 0 j=false) (T U : Nat) (later : T<U) :
    (∃ i, i<H+U ∧ w (T+i)≠w (U+i)) ∨
      ∃ i, i≤H+U ∧ X (T+i) 0≠X (U+i) 0 := by
  classical
  apply Classical.byContradiction
  intro neither
  have inputs (i : Nat) (hi : i<H+U) : w (T+i)=w (U+i) :=
    Classical.byContradiction (fun bad => neither (Or.inl ⟨i,hi,bad⟩))
  have outputs (i : Nat) (hi : i≤H+U) : X (T+i) 0=X (U+i) 0 :=
    Classical.byContradiction (fun bad => neither (Or.inr ⟨i,hi,bad⟩))
  have e := finite_readout ex ex T U (H+U) inputs outputs (H+U) (Nat.le_refl _)
  rw [(advancing_edge ex H on outside T).2 (H+U) (by omega),
    (advancing_edge ex H on outside U).1] at e
  exact Bool.noConfusion e

private theorem cut (s : Nat → Int → Bool) (update : W51.SevenHistory.Evolves s) (c : Int) :
    Evolves (fun t => s t (c+1)) (fun t j => s t (c-(j:Int))) := by
  constructor
  · intro t
    simpa using update t c
  · intro t j
    have e := update t (c-((j+1:Nat):Int))
    rw [show c-((j+1:Nat):Int)-1=c-((j+2:Nat):Int) by omega,
      show c-((j+1:Nat):Int)+1=c-(j:Int) by omega] at e
    exact e

/-- In a singleton spacetime, windows on the adjacent columns c,c+1
for c≥0 must diverge by tick c+U. The eastern observation at that
last tick is unnecessary. -/
theorem singleton_pair (s : Nat → Int → Bool) (update : W51.SevenHistory.Evolves s)
    (start : ∀ x, s 0 x=decide (x=0)) (c T U : Nat) (later : T<U) :
    (∃ i, i<c+U ∧ s (T+i) ((c:Int)+1)≠s (U+i) ((c:Int)+1)) ∨
      ∃ i, i≤c+U ∧ s (T+i) (c:Int)≠s (U+i) (c:Int) := by
  have on : s 0 ((c:Int)-(c:Int))=true := by simp [start]
  have outside (j : Nat) (hj : c<j) : s 0 ((c:Int)-(j:Int))=false := by
    rw [start]
    exact decide_eq_false (by omega)
  simpa using pair_defect (cut s update (c:Int)) c on outside T U later

/-- Only driver readings exposed by a white boundary can affect the
first western prefix. For the singleton center, this is the masking
used in desenyon's upstream R1 lemma maskedDefect. -/
theorem masked_readout {w v X Y} (ex : Evolves w X) (ey : Evolves v Y) (T U D : Nat)
    (input : ∀ i, i<D → X (T+i) 0=false → w (T+i)=v (U+i))
    (output : ∀ i, i≤D → X (T+i) 0=Y (U+i) 0) :
    ∀ j, j≤D → X T j=Y U j := by
  have effective {d Z} (e : Evolves d Z) : Evolves (fun t => Z t 0 || d t) Z := by
    refine ⟨?_,e.2⟩
    intro t
    rw [e.1]
    cases Z t 0 <;> rfl
  refine finite_readout (effective ex) (effective ey) T U D ?_ output
  intro i hi
  change (X (T+i) 0 || w (T+i))=(Y (U+i) 0 || v (U+i))
  rw [←output i (by omega)]
  cases atBoundary : X (T+i) 0 with
  | true => rfl
  | false => rw [input i hi atBoundary]

def LeftEdge (s : Nat → Int → Bool) (time : Nat) (b : Int) : Prop :=
  s time b=true ∧ ∀ x, x<b → s time x=false

/-- Rule 30 transports the first black cell west at speed one. -/
theorem moving_edge {s : Nat → Int → Bool} (update : W51.SevenHistory.Evolves s) (b : Int)
    (initial : LeftEdge s 0 b) (t : Nat) : LeftEdge s t (b-(t:Int)) := by
  induction t with
  | zero => simpa [LeftEdge] using initial
  | succ t ih =>
    constructor
    · rw [update,ih.2 _ (by omega),ih.2 _ (by omega),
        show b-((t+1:Nat):Int)+1=b-(t:Int) by omega,ih.1]
      rfl
    · intro x left
      rw [update,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl

/-- Finite masked Jen at any cut of an initially left-bounded row.
When the later tip is west of the observation, the paired readout
bound is the distance to that tip. Before the later tip arrives, its
first arrival supplies a direct central discrepancy. The finite
reconstruction argument is the sponsor's Rule30FiniteMaskedJen. -/
theorem left_edge_masked_pair (s : Nat → Int → Bool) (update : W51.SevenHistory.Evolves s)
    (b c : Int) (initial : LeftEdge s 0 b) (T U : Nat) (later : T<U) :
    (∃ i, i<(c-b+(U:Int)).natAbs ∧ s (T+i) c=false ∧ s (T+i) (c+1)≠s (U+i) (c+1)) ∨
      ∃ i, i≤(c-b+(U:Int)).natAbs ∧ s (T+i) c≠s (U+i) c := by
  let D := (c-b+(U:Int)).natAbs
  by_cases inside : 0≤c-b+(U:Int)
  · have right : (D:Int)=c-b+(U:Int) := Int.natAbs_of_nonneg inside
    classical
    apply Classical.byContradiction
    intro no
    have input (i : Nat) (hi : i<D) (off : s (T+i) c=false) :
        s (T+i) (c+1)=s (U+i) (c+1) :=
      Classical.byContradiction (fun bad => no (Or.inl ⟨i,hi,off,bad⟩))
    have output (i : Nat) (hi : i≤D) : s (T+i) c=s (U+i) c :=
      Classical.byContradiction (fun bad => no (Or.inr ⟨i,hi,bad⟩))
    have inp (i : Nat) (hi : i<D) (off : s (T+i) (c-((0:Nat):Int))=false) :=
      input i hi (by simpa using off)
    have out (i : Nat) (hi : i≤D) :
        s (T+i) (c-((0:Nat):Int))=s (U+i) (c-((0:Nat):Int)) := by
      simpa using output i hi
    have tip := masked_readout (cut s update c) (cut s update c) T U D inp out D (Nat.le_refl _)
    change s T (c-(D:Int))=s U (c-(D:Int)) at tip
    rw [show c-(D:Int)=b-(U:Int) by omega,
      (moving_edge update b initial T).2 _ (by omega),(moving_edge update b initial U).1] at tip
    exact Bool.noConfusion tip
  · have west : (D:Int)=-(c-b+(U:Int)) := Int.ofNat_natAbs_of_nonpos (by omega)
    have atEdge : c=b-((U+D:Nat):Int) := by omega
    refine Or.inr ⟨D,Nat.le_refl _,?_⟩
    have white := (moving_edge update b initial (T+D)).2 c (by omega)
    have black : s (U+D) c=true := by rw [atEdge]; exact (moving_edge update b initial (U+D)).1
    rw [white,black]
    decide


/-- The singleton specialization of the left-edge discrepancy estimate. -/
theorem singleton_masked_pair (s : Nat → Int → Bool) (update : W51.SevenHistory.Evolves s)
    (start : ∀ x, s 0 x=decide (x=0)) (c : Int) (T U : Nat) (later : T<U) :
    (∃ i, i<(c+(U:Int)).natAbs ∧ s (T+i) c=false ∧ s (T+i) (c+1)≠s (U+i) (c+1)) ∨
      ∃ i, i≤(c+(U:Int)).natAbs ∧ s (T+i) c≠s (U+i) c := by
  have edge : LeftEdge s 0 0 := by
    refine ⟨by simpa using start 0,?_⟩
    intro x hx
    rw [start]
    exact decide_eq_false (by omega)
  simpa using left_edge_masked_pair s update 0 c edge T U later

/-- For a positive finite seed, two parity windows starting at T<U
disagree by relative tick log₂(n)+U. -/
theorem integer_defect (n T U : Nat) (positive : 0<n) (later : T<U) :
    ∃ i, i≤n.log2+U ∧ orbit n (T+i)%2≠orbit n (U+i)%2 := by
  have on : western n 0 n.log2=true := Nat.testBit_log2 (Nat.ne_of_gt positive)
  have outside (j : Nat) (hj : n.log2<j) : western n 0 j=false :=
    Nat.testBit_lt_two_pow ((Nat.log2_lt (Nat.ne_of_gt positive)).mp hj)
  rcases pair_defect (integer_half n).1 n.log2 on outside T U later with impossible | hit
  · obtain ⟨_,_,ne⟩ := impossible
    exact (ne rfl).elim
  · obtain ⟨i,hi,ne⟩ := hit
    refine ⟨i,hi,fun same => ne ?_⟩
    change (orbit n (T+i)).testBit 0=(orbit n (U+i)).testBit 0
    rw [Nat.testBit_zero,Nat.testBit_zero,same]

def seed : Nat → Nat
  | 0 => 1
  | k+1 => 4*seed k+1

private theorem seed_value (k : Nat) : 3*seed k+1=2^(2*k+2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [seed,show 2*(k+1)+2=(2*k+2)+1+1 by omega,Nat.pow_succ,Nat.pow_succ]
    omega

theorem sharp_at_one (k : Nat) :
    (seed k).log2=2*k ∧
    (∀ i, i<2*k+1 →
      W51.ForcedPacked.cells (fun _ => false) (seed k) i 0=
      W51.ForcedPacked.cells (fun _ => false) (seed k) (1+i) 0) ∧
    W51.ForcedPacked.cells (fun _ => false) (seed k) (2*k+1) 0≠
      W51.ForcedPacked.cells (fun _ => false) (seed k) (1+(2*k+1)) 0 := by
  have value := seed_value k
  have expanded : 2^(2*k+2)=4*2^(2*k) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  have positive : 0<2^(2*k) := Nat.pow_pos (by decide)
  have nonzero : seed k≠0 := by omega
  have height : (seed k).log2=2*k := by
    apply (Nat.log2_eq_iff nonzero).mpr
    rw [Nat.pow_succ]
    omega
  have first := W51.InitialValuation.first_change true (seed k) (2*k+2)
    (show 2^(2*k+2) ∣ 3*seed k+1 by rw [value])
    (show ¬2^((2*k+2)+1) ∣ 3*seed k+1 by
      rw [value,Nat.pow_succ]
      intro divisible
      have le := Nat.le_of_dvd (Nat.pow_pos (by decide)) divisible
      omega)
  refine ⟨height,fun i hi => (first.1 i (by omega)).trans (first.1 (1+i) (by omega)).symm,?_⟩
  intro same
  apply first.2
  rw [show 2*k+2=1+(2*k+1) by omega,←same]
  exact first.1 _ (by omega)

#print axioms moving_edge
#print axioms left_edge_masked_pair
#print axioms finite_readout
#print axioms advancing_edge
#print axioms pair_defect
#print axioms singleton_pair
#print axioms masked_readout
#print axioms singleton_masked_pair
#print axioms integer_defect
#print axioms sharp_at_one
end W51.PairEcho
