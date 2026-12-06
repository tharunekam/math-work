import CentralResolution
import WindowBound90
import Orientation

namespace Erdos142Interval90.CentralFibre
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF
open Erdos142Interval90.CentralResolution Erdos142Interval90.TruthColumns

def RightContains (s : Nat → Bool) (core : Nat) : Prop :=
  Contains (fun j => s (45+j)) 45 core

def Alternatives (core k : Nat) (words : List Nat) : Prop :=
  ∀ {s : Nat → Bool}, Free s 90 → RightContains s core → k ≤ count s 0 45 →
    ∃ word ∈ words, Contains s 45 word

theorem of_cover {core k : Nat} (edges : List Edge) (words : List Nat)
    (ok : edges.all (Edge.check core) = true)
    (cover : ∀ {s : Nat → Bool}, Free s 45 → k ≤ count s 0 45 →
      ∃ m ∈ (edges.map Edge.support ++ words), Contains s 45 m) : Alternatives core k words := by
  intro s free right enough
  have front : Free s 45 := by
    intro a d pos room
    exact free a d pos (by omega)
  obtain ⟨m, present, contains⟩ := cover front enough
  rcases List.mem_append.mp present with blocked | viable
  · obtain ⟨edge, he, same⟩ := List.mem_map.mp blocked
    rw [←same] at contains
    exact False.elim (edge.missing (List.all_eq_true.mp ok edge he) free right contains)
  · exact ⟨m, viable, contains⟩

def Stops (word : Nat) : Prop :=
  ∀ {s : Nat → Bool}, Free s 90 → Contains s 45 word → count s 45 45 ≤ 20

def StopList (words : List Nat) : Prop := ∀ word ∈ words, Stops word

theorem stop_nil : StopList [] := by
  intro word empty
  cases empty

theorem stop_cons {head : Nat} {tail : List Nat} (first : Stops head) (rest : StopList tail) :
    StopList (head :: tail) := by
  intro word member
  rcases List.mem_cons.mp member with same | later
  · subst word
    exact first
  · exact rest word later

def mirrorCheck (word mirror : Nat) : Bool :=
  (List.range 45).all (fun j => decide (mirror.testBit j = word.testBit (44-j)))

theorem reflected_stop {word mirror : Nat} (agreement : mirrorCheck word mirror = true)
    (impossible : Alternatives mirror 21 []) : Stops word := by
  intro s free chosen
  have present : RightContains (Orientation.reflect 90 s) mirror := by
    intro j inside hit
    have link := List.all_eq_true.mp agreement j (List.mem_range.mpr inside)
    have same : mirror.testBit j = word.testBit (44-j) := of_decide_eq_true link
    have bit : word.testBit (44-j) = true := same.symm.trans hit
    have original := chosen (44-j) (by omega) bit
    change s (90-1-(45+j)) = true
    simpa only [show 90-1-(45+j)=44-j by omega] using original
  have counts : count (Orientation.reflect 90 s) 0 45 = count s 45 45 :=
    Orientation.count_reflect s 90 0 45 (by decide)
  apply Nat.le_of_not_lt
  intro large
  obtain ⟨_, empty, _⟩ := impossible (Orientation.free_reflect free) present (by omega)
  cases empty

theorem excludes_dense_pair {core : Nat} {words : List Nat} (alternatives : Alternatives core 20 words)
    (stops : ∀ word ∈ words, Stops word) {s : Nat → Bool} (free : Free s 90)
    (shared : mask s 45 45 &&& core = core) (right : 21 ≤ count s 45 45) : count s 0 45 ≤ 19 := by
  have physical : RightContains s core := by
    intro j inside bit
    have h := congrArg (fun w : Nat => w.testBit j) shared
    simpa only [Nat.testBit_and, bit, Bool.and_true, mask_testBit s 45 45 j inside] using h
  apply Nat.le_of_not_lt
  intro large
  obtain ⟨word, member, chosen⟩ := alternatives free physical (by omega)
  have impossible := stops word member free chosen
  omega

theorem total_of_twenty_one {core : Nat} {words : List Nat} (alternatives : Alternatives core 20 words)
    (stops : ∀ word ∈ words, Stops word) {s : Nat → Bool} (free : Free s 90)
    (shared : mask s 45 45 &&& core = core) (right : count s 45 45 = 21) : count s 0 90 ≤ 40 := by
  have left := excludes_dense_pair alternatives stops free shared (by omega)
  have sum : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

end Erdos142Interval90.CentralFibre
