import H11Obstruction
import SecondCutTransport

namespace TwoCutCertificate

open H11Obstruction (mark Row)
open SecondCutTransport (hit)

def base (k : ℕ) : ℤ := mark k
def first (t s : ℕ) : ℕ → ℤ := SecondCutTransport.translate base t s
def finalMarks (t s q b : ℕ) : ℕ → ℤ := SecondCutTransport.translate (first t s) q b

def Valid (w : Row) : Prop :=
  w.i < w.j ∧ w.j < 2049 ∧ w.u < w.v ∧ w.v < 2049 ∧
    ¬ ((w.j = w.v ∧ w.u = w.i) ∨ (w.j = w.i ∧ w.u = w.v))

def EqualSums (y : ℕ → ℤ) (w : Row) : Prop := y w.j + y w.u = y w.v + y w.i
def Good (y : ℕ → ℤ) (w : Row) : Prop := Valid w ∧ EqualSums y w
def Obstructed (y : ℕ → ℤ) : Prop := ∃ w, Good y w

instance (y : ℕ → ℤ) (w : Row) : Decidable (Good y w) := by
  unfold Good Valid EqualSums
  infer_instance

def Stable (lo hi k : ℕ) : Prop := k < lo ∨ hi ≤ k

def Uniform (t s lo hi : ℕ) (w : Row) : Prop :=
  lo ≤ hi ∧ Good (first t s) w ∧
    Stable lo hi w.i ∧ Stable lo hi w.j ∧ Stable lo hi w.u ∧ Stable lo hi w.v ∧
    hit lo w.j + hit lo w.u = hit lo w.v + hit lo w.i

instance (t s lo hi : ℕ) (w : Row) : Decidable (Uniform t s lo hi w) := by
  unfold Uniform Stable
  infer_instance

private theorem stable_hit {lo hi q k : ℕ} (h1 : lo ≤ q) (h2 : q ≤ hi)
    (h : Stable lo hi k) : hit q k = hit lo k := by
  unfold Stable at h
  unfold hit
  split_ifs <;> omega

theorem uniform_sound {t s lo hi : ℕ} {w : Row} (h : Uniform t s lo hi w)
    (q b : ℕ) (h1 : lo ≤ q) (h2 : q ≤ hi) : Obstructed (finalMarks t s q b) := by
  obtain ⟨_, ⟨hw, he⟩, hi', hj, hu, hv, hn⟩ := h
  refine ⟨w, hw, SecondCutTransport.collision_survives (first t s) q w.j w.u w.v w.i he ?_ b⟩
  rw [stable_hit h1 h2 hj, stable_hit h1 h2 hu, stable_hit h1 h2 hv, stable_hit h1 h2 hi']
  exact hn

def amounts (t s q : ℕ) : ℕ → List Row → Bool
  | _, [] => true
  | b, w :: ws => decide (Good (finalMarks t s q b) w) && amounts t s q (b+1) ws

private theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem amounts_sound {t s q : ℕ} (ws : List Row) (b k : ℕ)
    (hv : amounts t s q b ws = true) (hk : k < ws.length) :
    Obstructed (finalMarks t s q (b+k)) := by
  induction ws generalizing b k with
  | nil => simp at hk
  | cons w ws ih =>
    have hh := both hv
    have hgood : Good (finalMarks t s q b) w := of_decide_eq_true hh.1
    cases k with
    | zero => exact ⟨w, by simpa using hgood⟩
    | succ k =>
      have hh' := ih (b+1) k hh.2 (by simpa using hk)
      have he : b+1+k = b+(k+1) := by omega
      rw [he] at hh'
      exact hh'

inductive Segment where
  | constant (hi : ℕ) (w : Row)
  | residual (ws : List Row)

def coversSecond (t s : ℕ) : ℕ → List Segment → Bool
  | lo, [] => decide (2049 ≤ lo)
  | lo, .constant hi w :: rest =>
      decide (Uniform t s lo hi w) && coversSecond t s (hi+1) rest
  | lo, .residual ws :: rest =>
      (decide (ws.length+1 = mark lo - mark (lo-1)) && amounts t s lo 1 ws) &&
        coversSecond t s (lo+1) rest

theorem second_sound {t s : ℕ} (segs : List Segment) (lo q b : ℕ)
    (hv : coversSecond t s lo segs = true) (hlo : lo ≤ q) (hq : q < 2049)
    (hb : 0 < b) (hgap : b < mark q - mark (q-1)) : Obstructed (finalMarks t s q b) := by
  induction segs generalizing lo with
  | nil =>
    have h : 2049 ≤ lo := of_decide_eq_true hv
    omega
  | cons seg segs ih =>
    cases seg with
    | constant hi w =>
      have hh := both hv
      by_cases hc : q ≤ hi
      · exact uniform_sound (of_decide_eq_true hh.1) q b hlo hc
      · exact ih (hi+1) hh.2 (by omega)
    | residual ws =>
      have hh := both hv
      have hh' := both hh.1
      have hlen : ws.length+1 = mark lo - mark (lo-1) := of_decide_eq_true hh'.1
      by_cases he : lo = q
      · subst q
        have hr := amounts_sound ws 1 (b-1) hh'.2 (by omega)
        have hfix : 1+(b-1) = b := by omega
        rw [hfix] at hr
        exact hr
      · exact ih (lo+1) hh.2 (by omega)

def coversFirst (t : ℕ) : ℕ → List (List Segment) → Bool
  | _, [] => true
  | s, segs :: rest => coversSecond t s (t+1) segs && coversFirst t (s+1) rest

theorem first_sound {t : ℕ} (packs : List (List Segment)) (s k : ℕ)
    (hv : coversFirst t s packs = true) (hk : k < packs.length) :
    ∃ segs, coversSecond t (s+k) (t+1) segs = true := by
  induction packs generalizing s k with
  | nil => simp at hk
  | cons segs rest ih =>
    have hh := both hv
    cases k with
    | zero => exact ⟨segs, by simpa using hh.1⟩
    | succ k =>
      have hh' := ih (s+1) k hh.2 (by simpa using hk)
      have he : s+1+k = s+(k+1) := by omega
      rw [he] at hh'
      exact hh'

end TwoCutCertificate
