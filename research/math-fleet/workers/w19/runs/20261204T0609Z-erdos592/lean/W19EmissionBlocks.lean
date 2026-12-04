/- SPDX-License-Identifier: Apache-2.0
Strict chronological order for complete two-owner causal emission blocks. -/
import W19FreedomProgram
import Mathlib.Data.Nat.Basic
namespace W19EmissionBlocks
open W19FreedomProgram
abbrev Block := Bool × List Token

def labels (s : ℕ) : List Token → List ℕ
  | [] => []
  | t::ts => let n := s+1+t.1; n :: labels n ts

def lastAt (s : ℕ) : List Token → ℕ
  | [] => s
  | t::ts => lastAt (s+1+t.1) ts

theorem start_le_end (s : ℕ) (ts : List Token) : s ≤ lastAt s ts := by
  induction ts generalizing s with
  | nil => exact le_rfl
  | cons t ts ih => exact le_trans (by omega : s ≤ s+1+t.1) (ih _)

theorem labels_bounds (s : ℕ) (ts : List Token) : ∀ x ∈ labels s ts, s < x ∧ x ≤ lastAt s ts := by
  induction ts generalizing s with
  | nil => simp [labels]
  | cons t ts ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨by omega, start_le_end _ _⟩
    · obtain ⟨h₁,h₂⟩ := ih _ _ h
      exact ⟨by omega,h₂⟩

theorem labels_sorted (s : ℕ) (ts : List Token) : (labels s ts).Pairwise (· < ·) := by
  induction ts generalizing s with
  | nil => exact List.Pairwise.nil
  | cons t ts ih => exact List.pairwise_cons.mpr ⟨fun x hx => (labels_bounds _ _ x hx).1, ih _⟩

theorem fresh_chunk (s f x : ℕ) (hx : f < x) (xs : List Token) :
    ∀ y ∈ labels s ((x,true)::xs), f < y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · omega
  · have h := (labels_bounds _ _ _ hy).1; omega

def proj (side : Bool) : List Block → List Token
  | [] => []
  | (b,xs)::gs => if b = side then xs ++ proj side gs else proj side gs

def keys (a b : ℕ) : List Block → List ℕ
  | [] => []
  | (false,xs)::gs => labels a xs ++ keys (lastAt a xs) b gs
  | (true,xs)::gs => labels b xs ++ keys a (lastAt b xs) gs

def Chron (a b floor : ℕ) (gs : List Block) :=
  (keys a b gs).Pairwise (· < ·) ∧ ∀ x ∈ keys a b gs, floor < x

private theorem join_sorted {s floor : ℕ} {xs : List Token} {ys : List ℕ}
    (h : ∀ x ∈ labels s xs, floor < x) (he : floor ≤ lastAt s xs)
    (hy : ys.Pairwise (· < ·)) (hb : ∀ y ∈ ys, lastAt s xs < y) :
    (labels s xs ++ ys).Pairwise (· < ·) ∧ ∀ x ∈ labels s xs ++ ys, floor < x :=
  ⟨List.pairwise_append.mpr ⟨labels_sorted _ _,hy, fun x hx y hy' =>
      lt_of_le_of_lt (labels_bounds _ _ x hx).2 (hb y hy')⟩,
    fun x hx => (List.mem_append.mp hx).elim (h x) (fun hy' => lt_of_le_of_lt he (hb _ hy'))⟩

theorem prependA {a b f : ℕ} {xs : List Token} {gs : List Block}
    (h : ∀ x ∈ labels a xs, f < x) (he : f ≤ lastAt a xs)
    (hr : Chron (lastAt a xs) b (lastAt a xs) gs) :
    Chron a b f ((false,xs)::gs) := join_sorted h he hr.1 hr.2

theorem prependB {a b f : ℕ} {xs : List Token} {gs : List Block}
    (h : ∀ x ∈ labels b xs, f < x) (he : f ≤ lastAt b xs)
    (hr : Chron a (lastAt b xs) (lastAt b xs) gs) :
    Chron a b f ((true,xs)::gs) := join_sorted h he hr.1 hr.2

def shape : ℕ → List Bool
  | 0 => [false]
  | n+1 => false::true::shape n

def Controlled (g : Block) := ∃ x xs, g.2 = (x,true)::plain xs
def Initial (g : Block) := ∃ l x r, g.2 = plain l ++ [(x,true)] ++ plain r
end W19EmissionBlocks
