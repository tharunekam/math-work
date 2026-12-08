import DiameterObserverReflection
import RegularChordOrder

noncomputable section
namespace Erdos132.DiameterObserverReflection
open Finset
open scoped Classical
open Erdos132.RegularChordOrder (angle sqChord count)
open Erdos132.OrderedChordMismatch (Cadence)

def chordWindow (n p : ℕ) (r s : ℝ) (start len : ℕ) : Finset ℝ :=
  Finset.univ.image (fun i : Fin len => sqChord n p r s (start+i.val))

private theorem window_mono {n p start len : ℕ} {r s : ℝ} (hn : 0<n) (hp : p≤1)
    (hr : 0<r) (hs : 0<s) (inside : start+len≤count n p) :
    StrictMono (fun i : Fin len => sqChord n p r s (start+i.val)) := by
  let idx (i : Fin len) : Fin (count n p) := ⟨start+i.val,by have lt := i.isLt; omega⟩
  intro i j lt
  have order : idx i<idx j := by
    change start+i.val<start+j.val
    exact Nat.add_lt_add_left lt start
  exact Erdos132.RegularChordOrder.chord_strict hn hp hr hs order

theorem chordWindow_card {n p start len : ℕ} {r s : ℝ} (hn : 0<n) (hp : p≤1)
    (hr : 0<r) (hs : 0<s) (inside : start+len≤count n p) :
    (chordWindow n p r s start len).card=len := by
  unfold chordWindow
  rw [Finset.card_image_of_injective _ (window_mono hn hp hr hs inside).injective]
  simp

/-- The sorted square lengths in every contiguous angular window have precisely
    the required cosine recurrence, including after deleting an extreme sample. -/
theorem chordWindow_cadence {n p start len : ℕ} {r s : ℝ} (hn : 0<n) (hp : p≤1)
    (hr : 0<r) (hs : 0<s) (inside : start+len≤count n p) :
    Cadence (Real.cos (2*Real.pi/(n:ℝ))) (r^2+s^2) (chordWindow n p r s start len).sort := by
  let f (i : Fin len) := sqChord n p r s (start+i.val)
  have mono : StrictMono f := window_mono hn hp hr hs inside
  have ord : (List.ofFn f).Pairwise (· < ·) := List.pairwise_ofFn.mpr mono
  have sorted : (chordWindow n p r s start len).sort=List.ofFn f := by
    apply (Finset.sortedLT_sort _).eq_of_mem_iff ord.sortedLT
    intro y
    simp [chordWindow,f,List.mem_ofFn',Set.mem_range]
  have angular (i : ℕ) : angle n p i = (p:ℝ)*Real.pi/n+(i:ℝ)*(2*Real.pi/n) := by
    unfold angle
    push_cast
    ring
  rw [sorted]
  have h := Erdos132.CyclicChordRecurrence.sample_cadence (r^2+s^2) (2*r*s)
    ((p:ℝ)*Real.pi/n) (2*Real.pi/n) start len
  simpa only [f,sqChord,angular,Erdos132.CyclicChordRecurrence.sample] using h

private theorem nontrivial_pitch {n : ℕ} (hn : 2≤n) : Real.cos (2*Real.pi/(n:ℝ))≠1 := by
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have order : (2:ℝ)≤n := by exact_mod_cast hn
  have pos : 0<2*Real.pi/(n:ℝ) := div_pos (mul_pos (by norm_num) Real.pi_pos) npos
  have top : 2*Real.pi/(n:ℝ)≤Real.pi := by
    apply (div_le_iff₀ npos).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr order) Real.pi_pos.le]
  have smaller := Real.strictAntiOn_cos (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (show 2*Real.pi/(n:ℝ)∈Set.Icc 0 Real.pi from ⟨pos.le,top⟩) pos
  rw [Real.cos_zero] at smaller
  exact smaller.ne

/-- For an odd or even aligned polygon, the measured short chords occupying
    m−1 slots inside a single m-slot observer window force unit observer radius. -/
theorem radius_of_chord_windows (n m p start : ℕ) (w : ℂ) (hn : 2≤n) (many : 6≤m)
    (hp : p≤1) (wpos : 0<‖w‖) (oldRange : 1+(m-1)≤count n 0)
    (spokeRange : start+m≤count n p)
    (included : chordWindow n 0 1 1 1 (m-1) ⊆ chordWindow n p 1 ‖w‖ start m) : ‖w‖=1 := by
  let G := chordWindow n 0 1 1 1 (m-1)
  let B := chordWindow n p 1 ‖w‖ start m
  have npos : 0<n := by omega
  have gsize : G.card=m-1 := chordWindow_card npos (by decide) zero_lt_one zero_lt_one oldRange
  have bsize : B.card=m := chordWindow_card npos hp zero_lt_one wpos spokeRange
  have old := chordWindow_cadence (r:=(1:ℝ)) (s:=(1:ℝ)) npos (by decide) zero_lt_one zero_lt_one oldRange
  have spokes := chordWindow_cadence (r:=(1:ℝ)) (s:=‖w‖) npos hp zero_lt_one wpos spokeRange
  apply radius_of_one_extra G B (Real.cos (2*Real.pi/n)) w (by omega) included (by omega) (nontrivial_pitch hn)
  · norm_num at old
    exact old
  · norm_num at spokes
    exact spokes

end Erdos132.DiameterObserverReflection
#print axioms Erdos132.DiameterObserverReflection.chordWindow_card
#print axioms Erdos132.DiameterObserverReflection.chordWindow_cadence
#print axioms Erdos132.DiameterObserverReflection.radius_of_chord_windows
