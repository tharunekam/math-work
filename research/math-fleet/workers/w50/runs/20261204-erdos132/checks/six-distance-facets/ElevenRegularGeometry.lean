import DiameterSeparation
import ElevenDiameterTransversal
import DiameterCycleOrbit

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace Erdos132.ElevenRegular

open Erdos132.CircleChordProgressions renaming sq → chordNormSq
open Erdos132.DiameterFrame (Endpoint cyclic det no_same_arc sq_swap)
open Erdos132.ElevenDiameter (edge meet vertices internal expected)
open Erdos132.DiameterCycleOrbit (index step fullDiameter counterclockwise)

def first (e : Nat) : Fin 11 := ⟨(edge e).1%11,Nat.mod_lt _ (by decide)⟩
def last (e : Nat) : Fin 11 := ⟨(edge e).2%11,Nat.mod_lt _ (by decide)⟩
def selected (mask : Nat) : Finset (Fin 11) := Finset.univ.filter (fun i=>mask.testBit i.val)

private theorem bounds : ∀ e : Fin 55, (edge e).1<11 ∧ (edge e).2<11 := by decide
private theorem enum_pair : ∀ a b : Fin 11, a≠b → ∃e : Fin 55,
    (first e=a ∧ last e=b) ∨ (first e=b ∧ last e=a) := by decide
private theorem card_mask : ∀ m : Fin 2048, (vertices m).length=6 → (selected m).card=6 := by
  decide
private theorem noncross : ∀ s t : Fin 55, meet s t=false →
    first s≠last s ∧ first t≠first s ∧ first t≠last s ∧ last t≠first s ∧ last t≠last s ∧
    ((cyclic (first s) (last s) (first t) ∧ cyclic (first s) (last s) (last t)) ∨
    (cyclic (last s) (first s) (first t) ∧ cyclic (last s) (first s) (last t))) := by
  unfold cyclic
  decide
private theorem expected_pair : ∀ i j : Fin 11, fullDiameter i j → ∃e : Fin 55,
    e.val ∈ expected ∧ ((first e=i ∧ last e=j) ∨ (first e=j ∧ last e=i)) := by
  unfold fullDiameter
  decide
private theorem some_diameter : ∀ i : Fin 11, ∃j : Fin 11, fullDiameter i j := by
  unfold fullDiameter
  decide
private theorem cycle_agrees : ∀ i j k : Fin 11, counterclockwise i j k → cyclic i j k := by
  unfold counterclockwise cyclic
  decide
private theorem step_away : ∀i : Fin 11,∀ k : Fin 5,step i (k.val+1)≠i := by decide

private theorem inside {m : Nat} {e : Fin 55}
    (ha : first e∈selected m) (hb : last e∈selected m) : e.val∈internal m := by
  obtain ⟨a,b⟩ := bounds e
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr e.isLt,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · simpa [first,Nat.mod_eq_of_lt a] using (Finset.mem_filter.mp ha).2
  · simpa [last,Nat.mod_eq_of_lt b] using (Finset.mem_filter.mp hb).2

def HitsSix (p : Fin 11 → ℂ) (D : ℝ) : Prop :=
  ∀ T : Finset (Fin 11), T.card=6 → ∃a∈T,∃b∈T,a≠b ∧ chordNormSq (p a-p b)=D

private def uses (p : Fin 11 → ℂ) (D : ℝ) (e : Nat) : Prop :=
  e<55 ∧ chordNormSq (p (last e)-p (first e))=D

private theorem graph_conditions (p : Fin 11 → ℂ) (inj : Function.Injective p) (D : ℝ)
    (bound : ∀ i j,chordNormSq (p i-p j)≤D)
    (orient : ∀ i j k,cyclic i j k → Endpoint p D i → Endpoint p D j → Endpoint p D k →
      0<det (p j-p i) (p k-p i)) (hits : HitsSix p D) :
    Erdos132.ElevenDiameter.Conditions (uses p D) := by
  constructor
  · intro s t hs ht
    rcases hs with ⟨ls,ds⟩
    rcases ht with ⟨lt,dt⟩
    cases eq : meet s t with
    | true => rfl
    | false =>
      obtain ⟨ne,ca,cb,da,db,dirs⟩ := noncross ⟨s,ls⟩ ⟨t,lt⟩ eq
      exfalso
      rcases dirs with ⟨a,b⟩|⟨a,b⟩
      · exact no_same_arc p inj D bound orient ne ca cb da db ds dt a b
      · exact no_same_arc p inj D bound orient ne.symm cb ca db da
          ((sq_swap _ _).trans ds) dt a b
  · intro m small six
    obtain ⟨a,ha,b,hb,ne,h⟩ := hits (selected m) (card_mask ⟨m,small⟩ six)
    obtain ⟨e,order⟩ := enum_pair a b ne
    rcases order with ⟨ea,eb⟩|⟨eb,ea⟩
    · exact ⟨e.val,inside (by simpa only [ea] using ha) (by simpa only [eb] using hb),e.isLt,by simpa [ea,eb,sq_swap (p b) (p a)] using h⟩
    · exact ⟨e.val,inside (by simpa only [eb] using hb) (by simpa only [ea] using ha),e.isLt,by simpa [ea,eb] using h⟩

/-- Every six sites containing a diameter forces all step-five chords to have
that length. The cyclic orientation is required only at actual diameter sites. -/
theorem full_cycle (p : Fin 11 → ℂ) (inj : Function.Injective p) (D : ℝ)
    (bound : ∀ i j,chordNormSq (p i-p j)≤D)
    (orient : ∀ i j k,cyclic i j k → Endpoint p D i → Endpoint p D j → Endpoint p D k →
      0<det (p j-p i) (p k-p i)) (hits : HitsSix p D) :
    ∀ i j, fullDiameter i j → chordNormSq (p i-p j)=D := by
  have g := graph_conditions p inj D bound orient hits
  intro i j h
  obtain ⟨e,mem,order⟩ := expected_pair i j h
  have val := (Erdos132.ElevenDiameter.forced g e.val mem).2
  rcases order with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at val
    exact (sq_swap _ _).trans val
  · simpa only [a,b] using val

theorem hits_reindex (p : Fin 11 → ℂ) (D : ℝ) (e : Fin 11 ≃ Fin 11) (hits : HitsSix p D) :
    HitsSix (p ∘ e) D := by
  intro T hcard
  obtain ⟨a,ha,b,hb,ne,dist⟩ := hits (T.map e.toEmbedding) (by simpa using hcard)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
  exact ⟨i,hi,j,hj,fun eq => ne (congrArg e eq),dist⟩

/-- A classification-free regular eleven-gon result. The finite star and Gram
certificate supplies the six-site diameter hitting premise for a capped set. -/
theorem regular_from_hits (p : Fin 11 → ℂ) (inj : Function.Injective p)
    (a b : Fin 11) (ne : a≠b) (D : ℝ) (diam : chordNormSq (p b-p a)=D)
    (bound : ∀ i j,chordNormSq (p i-p j)≤D) (hits : HitsSix p D)
    (v : Fin 5 → ℝ) (sorted : StrictMono v)
    (palette : ∀ i j,i≠j → ∃r,chordNormSq (p i-p j)=v r) :
    ∃e : Fin 11 ≃ Fin 11,∃ C W q : ℂ, W≠0 ∧ q^11=1 ∧ q≠1 ∧
      ∀i,i≤11 → p (e (index i))=C+W*q^i := by
  obtain ⟨e,order⟩ : ∃ e : Fin 11 ≃ Fin 11,∀ i j k,cyclic i j k →
      Endpoint p D (e i) → Endpoint p D (e j) → Endpoint p D (e k) →
      0<det (p (e j)-p (e i)) (p (e k)-p (e i)) := by
    simpa only [Fintype.card_fin,diam] using Erdos132.DiameterFrame.ordered_diameter p inj a b ne
      (fun i j => (bound i j).trans_eq diam.symm)
  let P := p ∘ e
  have endpoints (i : Fin 11) : Endpoint P D i → Endpoint p D (e i) := by
    rintro ⟨j,h⟩
    exact ⟨e j,h⟩
  have orient : ∀i j k,cyclic i j k → Endpoint P D i → Endpoint P D j → Endpoint P D k →
      0<det (P j-P i) (P k-P i) :=
    fun i j k h x y z => order i j k h (endpoints _ x) (endpoints _ y) (endpoints _ z)
  have allDiam := full_cycle P (inj.comp e.injective) D (fun i j=>bound _ _) orient (hits_reindex p D e hits)
  have every (i : Fin 11) : Endpoint P D i := by
    obtain ⟨j,h⟩ := some_diameter i
    exact ⟨j,allDiam i j h⟩
  refine ⟨e,?_⟩
  exact Erdos132.DiameterCycleOrbit.regular P (inj.comp e.injective)
    (fun i j k cyc=>orient i j k (cycle_agrees i j k cyc) (every i) (every j) (every k))
    D allDiam v sorted (fun i k => palette _ _ (e.injective.ne (step_away i k)))

end Erdos132.ElevenRegular
#print axioms Erdos132.ElevenRegular.full_cycle
#print axioms Erdos132.ElevenRegular.hits_reindex
#print axioms Erdos132.ElevenRegular.regular_from_hits
