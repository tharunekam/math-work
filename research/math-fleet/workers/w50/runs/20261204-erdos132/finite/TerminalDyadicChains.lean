import TerminalAnnulus
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.TerminalDyadicChains
open Finset

def Reaches (d t : ℝ) : Prop := ∃ k : ℕ, 2^k*d=t

/-- Starting from a positive realized length, repeated doubling reaches
a terminal in the original finite length set. -/
theorem reaches_terminal (J : Finset ℝ) {d : ℝ} (hd : d∈J) (pos : 0<d) :
    ∃ t ∈ TerminalAnnulus.terminals J, Reaches d t := by
  classical
  let Q := J.filter fun t => Reaches d t
  have start : d ∈ Q := mem_filter.mpr ⟨hd,0,by simp⟩
  let t := Q.max' ⟨d,start⟩
  have ht : t∈Q := Q.max'_mem _
  obtain ⟨member,k,scale⟩ := mem_filter.mp ht
  have d_le : d≤t := le_max' Q d start
  refine ⟨t,mem_filter.mpr ⟨member,?_⟩,k,scale⟩
  intro successor
  have next : 2*t∈Q := mem_filter.mpr ⟨successor,k+1,by rw [pow_succ,←scale]; ring⟩
  have last : 2*t≤t := le_max' Q (2*t) next
  linarith

/-- Two lengths comparable with the same terminal by whole powers of two
are separated by at least a factor of two whenever they are distinct. -/
theorem separated {u v t : ℝ} (pos : 0<u) (small : u<v)
    (one : Reaches u t) (two : Reaches v t) : 2*u≤v := by
  obtain ⟨m,hm⟩ := one
  obtain ⟨n,hn⟩ := two
  have pn : 0<(2:ℝ)^n := pow_pos (by norm_num) _
  have gt : n<m := by
    by_contra! lo
    have powers := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) lo
    have sub := mul_le_mul_of_nonneg_right powers pos.le
    have strictly := mul_lt_mul_of_pos_left small pn
    linarith only [hm,hn,sub,strictly]
  have powers := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.succ_le_of_lt gt)
  have sub := mul_le_mul_of_nonneg_right powers pos.le
  have scaled : (2:ℝ)^n*(2*u) ≤ (2:ℝ)^n*v := calc
    (2:ℝ)^n*(2*u) = (2:ℝ)^(n+1)*u := by rw [pow_succ]; ring
    _ ≤ (2:ℝ)^m*u := sub
    _ = (2:ℝ)^n*v := hm.trans hn.symm
  by_contra! no
  exact (not_lt_of_ge scaled) (mul_lt_mul_of_pos_left no pn)

end Erdos132.TerminalDyadicChains

#print axioms Erdos132.TerminalDyadicChains.reaches_terminal
#print axioms Erdos132.TerminalDyadicChains.separated
