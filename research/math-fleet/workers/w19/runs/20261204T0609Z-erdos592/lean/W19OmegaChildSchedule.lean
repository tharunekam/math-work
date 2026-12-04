/- SPDX-License-Identifier: Apache-2.0
A single preorder clock for a root and its arbitrarily many height-one
children, including each filler child. Child capacities depend on the
previous complete row, so later successor maxima exceed earlier leaves.
-/
import W19OmegaGlobalCuts
namespace W19OmegaChildSchedule
open Set W19OmegaGlobalCuts W19OmegaRootCuts
noncomputable section

structure Data where
  f : ℕ → ℕ
  seed : ℕ
  width : ℕ
  sizes : ℕ → ℕ

namespace Data

variable (D : Data)

def msg (t : ℕ) := tick D.f t 0
def rootSlot (i : ℕ) := D.msg (D.seed+i+1)
def rootCap := D.rootSlot D.width
def allocated : Set ℕ := D.rootSlot '' Iio D.width

def clock : ℕ → ℕ
  | 0 => D.seed+D.width+1
  | j+1 =>
    let s := clock j
    let n := D.sizes j
    s+n+3+D.msg (s+n+1)

def childSlot (j r : ℕ) := D.msg (D.clock j+r+1)
def childCap (j : ℕ) := D.childSlot j (D.sizes j)
def time (j i : ℕ) := D.clock j+D.sizes j+2+i

theorem msg_mono (hf : StrictMono D.f) : StrictMono D.msg := fun _ _ h => hf (by omega)
theorem root_mono (hf : StrictMono D.f) : StrictMono D.rootSlot :=
  fun _ _ h => D.msg_mono hf (by omega)
theorem child_mono (hf : StrictMono D.f) (j : ℕ) : StrictMono (D.childSlot j) :=
  fun _ _ h => D.msg_mono hf (by omega)

theorem allocated_lt (hf : StrictMono D.f) {j : ℕ} (h : j∈D.allocated) : j<D.rootCap := by
  obtain ⟨r,hr,rfl⟩ := h
  exact D.root_mono hf hr

theorem clock_mono : StrictMono D.clock := strictMono_nat_of_lt_succ (fun j => by
  change D.clock j<D.clock j+D.sizes j+3+D.msg (D.clock j+D.sizes j+1)
  omega)

theorem time_lt_next (j i : ℕ) (hi : i≤D.childCap j) : D.time j i<D.clock (j+1) := by
  change i≤D.msg (D.clock j+D.sizes j+1) at hi
  change D.clock j+D.sizes j+2+i<D.clock j+D.sizes j+3+D.msg (D.clock j+D.sizes j+1)
  omega

theorem later_child {j k : ℕ} (lt : j<k) (i : ℕ) (hi : i≤D.childCap j) (r : ℕ) :
    D.time j i<D.clock k+r+1 :=
  ((D.time_lt_next j i hi).trans_le (D.clock_mono.monotone lt)).trans_le (by omega)

theorem time_unique {j k i l : ℕ} (hi : i≤D.childCap j) (hl : l≤D.childCap k)
    (eq : D.time j i=D.time k l) : j=k ∧ i=l := by
  have ord {a b u v : ℕ} (hu : u≤D.childCap a) (h : a<b) : D.time a u<D.time b v := by
    have sep := (D.time_lt_next a u hu).trans_le (D.clock_mono.monotone h)
    exact sep.trans_le (by unfold time; omega)
  rcases lt_trichotomy j k with less|rfl|greater
  · exact ((ord (v:=l) hi less).ne eq).elim
  · exact ⟨rfl,by unfold time at eq; omega⟩
  · exact ((ord (v:=i) hl greater).ne eq.symm).elim

def times : Set ℕ := {q | ∃ j≤D.rootCap,∃ i≤D.childCap j, q=D.time j i}
def marks (P : ℕ → Set ℕ) : Set ℕ :=
  {q | ∃ j∈D.allocated,∃ r∈P j,q=D.time j (D.childSlot j r)}

def Bounds (P : ℕ → Set ℕ) := ∀ j r, r∈P j → r<D.sizes j

theorem marks_sub (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P) :
    D.marks P⊆D.times := by
  rintro _ ⟨j,hj,r,hr,rfl⟩
  exact ⟨j,(D.allocated_lt hf hj).le,_,(D.child_mono hf j (hp j r hr)).le,rfl⟩

theorem marks_later (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P) :
    ∀ i∈D.marks P,∃ j∈D.times,i<j := by
  rintro _ ⟨j,hj,r,hr,rfl⟩
  have h := D.child_mono hf j (hp j r hr)
  refine ⟨D.time j (D.childSlot j r+1),⟨j,(D.allocated_lt hf hj).le,_,Nat.succ_le_of_lt h,rfl⟩,?_⟩
  unfold time
  omega

theorem mark_at (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P)
    {j i : ℕ} (hi : i≤D.childCap j) :
    D.time j i∈D.marks P ↔ j∈D.allocated ∧ i∈D.childSlot j '' P j := by
  constructor
  · rintro ⟨k,hk,r,hr,eq⟩
    obtain ⟨rfl,rfl⟩ := D.time_unique hi (D.child_mono hf k (hp k r hr)).le eq
    exact ⟨hk,r,hr,rfl⟩
  · rintro ⟨hj,r,hr,rfl⟩
    exact ⟨j,hj,r,hr,rfl⟩

def A := stream D.f 0 D.times
def B (P : ℕ → Set ℕ) (t : ℕ) := stream D.f t (D.marks P)

theorem cut_at (hf : StrictMono D.f) {P : ℕ → Set ℕ} (hp : D.Bounds P)
    {t : ℕ} (ht : 0<t) (ht' : t<3) {j i : ℕ} (hi : i≤D.childCap j) :
    Cut D.A (D.B P t) (D.msg (D.time j i)) ↔ j∈D.allocated ∧ i∈D.childSlot j '' P j :=
  (W19OmegaGlobalCuts.cut_iff hf (D.marks_sub hf hp) (D.marks_later hf hp) ht ht' _).trans
    (D.mark_at hf hp hi)

theorem root_before_child (hf : StrictMono D.f) (j r : ℕ) : D.rootCap<D.childSlot j r := by
  have h := D.clock_mono.monotone (Nat.zero_le j)
  change D.seed+D.width+1≤D.clock j at h
  apply D.msg_mono hf
  omega

theorem child_before_leaf (hf : StrictMono D.f) (j i : ℕ) : D.childCap j<D.msg (D.time j i) :=
  D.msg_mono hf (by unfold time; omega)

theorem leaf_before_next_child (hf : StrictMono D.f) {j k : ℕ} (h : j<k) (i r : ℕ)
    (hi : i≤D.childCap j) : D.msg (D.time j i)<D.childSlot k r :=
  D.msg_mono hf (D.later_child h i hi r)

end Data
end
end W19OmegaChildSchedule
