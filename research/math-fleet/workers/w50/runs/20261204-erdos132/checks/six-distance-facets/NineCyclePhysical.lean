import PlanarGram
import ReflectedGramCore
import Mathlib.Tactic.LinearCombination

namespace Erdos132.NineCyclePhysical
open Erdos132.PlanarGram (Plane sqDist sqDist_coords)
open Erdos132.ReflectedPattern (digit)

noncomputable def value {n k : Nat} [NeZero k] (word : Nat) (x : Fin k → ℝ) (i j : Fin n) : ℝ :=
  if i=j then 0 else x ⟨digit n word i j % k,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩

def det9 (a b c d e f g h i : ℝ) : ℝ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

private theorem plane_minor (o a b c d e f : Plane) :
    let m := fun i j => sqDist o i+sqDist o j-sqDist i j
    det9 (m a d) (m a e) (m a f) (m b d) (m b e) (m b f) (m c d) (m c e) (m c f)=0 := by
  dsimp only
  simp only [det9,sqDist_coords]
  ring

private theorem observed_minor {n k : Nat} [NeZero k] {word : Nat} (p : Fin n → Plane) (x : Fin k → ℝ)
    (seen : ∀ i j,sqDist (p i) (p j)=value word x i j) (o a b c d e f : Fin n) :
    let m := fun i j => value word x o i+value word x o j-value word x i j
    det9 (m a d) (m a e) (m a f) (m b d) (m b e) (m b f) (m c d) (m c e) (m c f)=0 := by
  simpa only [seen] using plane_minor (p o) (p a) (p b) (p c) (p d) (p e) (p f)

theorem no_word_001121023401330 (p : Fin 6 → Plane) (x : Fin 5 → ℝ)
    (distinct : Function.Injective x) (nonzero : ∀ c,x c≠0)
    (seen : ∀ i j,sqDist (p i) (p j)=value 1864607244864 x i j) : False := by
  have h0 := observed_minor p x seen 2 0 1 3 0 1 3
  change det9 (x 0+x 0-0) (x 0+x 1-x 0) (x 0+x 4-x 1) (x 1+x 0-x 0) (x 1+x 1-0) (x 1+x 4-x 0) (x 4+x 0-x 1) (x 4+x 1-x 0) (x 4+x 4-0)=0 at h0
  have h1 := observed_minor p x seen 2 0 1 3 0 3 5
  change det9 (x 0+x 0-0) (x 0+x 4-x 1) (x 0+x 1-x 2) (x 1+x 0-x 0) (x 1+x 4-x 0) (x 1+x 1-x 3) (x 4+x 0-x 1) (x 4+x 4-0) (x 4+x 1-x 3)=0 at h1
  have h2 := observed_minor p x seen 2 0 3 4 0 4 5
  change det9 (x 0+x 0-0) (x 0+x 0-x 1) (x 0+x 1-x 2) (x 4+x 0-x 1) (x 4+x 0-x 3) (x 4+x 1-x 3) (x 0+x 0-x 1) (x 0+x 0-0) (x 0+x 1-x 0)=0 at h2
  have h3 := observed_minor p x seen 2 0 1 3 1 3 5
  change det9 (x 0+x 1-x 0) (x 0+x 4-x 1) (x 0+x 1-x 2) (x 1+x 1-0) (x 1+x 4-x 0) (x 1+x 1-x 3) (x 4+x 1-x 0) (x 4+x 4-0) (x 4+x 1-x 3)=0 at h3
  have h4 := observed_minor p x seen 2 0 4 5 3 4 5
  change det9 (x 0+x 4-x 1) (x 0+x 0-x 1) (x 0+x 1-x 2) (x 0+x 4-x 3) (x 0+x 0-0) (x 0+x 1-x 0) (x 1+x 4-x 3) (x 1+x 0-x 0) (x 1+x 1-0)=0 at h4
  simp only [det9] at h0 h1 h2 h3 h4
  have impossible : 2*(x 1-x 0)*(x 1-x 0)*(x 4-x 2)=0 := by
    linear_combination h0 + h1 + h2 - h3 - h4
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) (sub_ne_zero.mpr (distinct.ne (by decide : (1:Fin 5)≠0)))) (sub_ne_zero.mpr (distinct.ne (by decide : (1:Fin 5)≠0)))) (sub_ne_zero.mpr (distinct.ne (by decide : (4:Fin 5)≠2)))) impossible

theorem no_word_001121033304404 (p : Fin 6 → Plane) (x : Fin 5 → ℝ)
    (distinct : Function.Injective x) (nonzero : ∀ c,x c≠0)
    (seen : ∀ i j,sqDist (p i) (p j)=value 17901883007552 x i j) : False := by
  have h0 := observed_minor p x seen 4 0 1 5 2 3 5
  change det9 (x 1+x 0-x 0) (x 1+x 4-x 1) (x 1+x 4-x 2) (x 3+x 0-x 1) (x 3+x 4-x 0) (x 3+x 4-x 3) (x 4+x 0-x 4) (x 4+x 4-x 0) (x 4+x 4-0)=0 at h0
  have h1 := observed_minor p x seen 4 0 2 5 1 2 5
  change det9 (x 1+x 3-x 0) (x 1+x 0-x 0) (x 1+x 4-x 2) (x 0+x 3-x 1) (x 0+x 0-0) (x 0+x 4-x 4) (x 4+x 3-x 3) (x 4+x 0-x 4) (x 4+x 4-0)=0 at h1
  have h2 := observed_minor p x seen 4 0 3 5 1 3 5
  change det9 (x 1+x 3-x 0) (x 1+x 4-x 1) (x 1+x 4-x 2) (x 4+x 3-x 0) (x 4+x 4-0) (x 4+x 4-x 0) (x 4+x 3-x 3) (x 4+x 4-x 0) (x 4+x 4-0)=0 at h2
  simp only [det9] at h0 h1 h2
  have impossible : 2*(x 2)*(x 4)*(x 1-x 0)=0 := by
    linear_combination h0 + h1 - h2
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) (nonzero 2)) (nonzero 4)) (sub_ne_zero.mpr (distinct.ne (by decide : (1:Fin 5)≠0)))) impossible

theorem no_word_001120231323240 (p : Fin 6 → Plane) (x : Fin 5 → ℝ)
    (distinct : Function.Injective x) (nonzero : ∀ c,x c≠0)
    (seen : ∀ i j,sqDist (p i) (p j)=value 2364805751360 x i j) : False := by
  have h0 := observed_minor p x seen 0 1 2 3 1 3 4
  change det9 (x 0+x 0-0) (x 0+x 1-x 2) (x 0+x 1-x 3) (x 0+x 0-x 0) (x 0+x 1-x 3) (x 0+x 1-x 2) (x 1+x 0-x 2) (x 1+x 1-0) (x 1+x 1-x 2)=0 at h0
  have h1 := observed_minor p x seen 0 1 2 3 1 3 5
  change det9 (x 0+x 0-0) (x 0+x 1-x 2) (x 0+x 2-x 1) (x 0+x 0-x 0) (x 0+x 1-x 3) (x 0+x 2-x 3) (x 1+x 0-x 2) (x 1+x 1-0) (x 1+x 2-x 4)=0 at h1
  have h2 := observed_minor p x seen 0 1 2 3 1 4 5
  change det9 (x 0+x 0-0) (x 0+x 1-x 3) (x 0+x 2-x 1) (x 0+x 0-x 0) (x 0+x 1-x 2) (x 0+x 2-x 3) (x 1+x 0-x 2) (x 1+x 1-x 2) (x 1+x 2-x 4)=0 at h2
  have h3 := observed_minor p x seen 0 1 2 3 3 4 5
  change det9 (x 0+x 1-x 2) (x 0+x 1-x 3) (x 0+x 2-x 1) (x 0+x 1-x 3) (x 0+x 1-x 2) (x 0+x 2-x 3) (x 1+x 1-0) (x 1+x 1-x 2) (x 1+x 2-x 4)=0 at h3
  have h4 := observed_minor p x seen 0 1 2 4 1 3 5
  change det9 (x 0+x 0-0) (x 0+x 1-x 2) (x 0+x 2-x 1) (x 0+x 0-x 0) (x 0+x 1-x 3) (x 0+x 2-x 3) (x 1+x 0-x 3) (x 1+x 1-x 2) (x 1+x 2-x 0)=0 at h4
  have h5 := observed_minor p x seen 0 1 2 5 3 4 5
  change det9 (x 0+x 1-x 2) (x 0+x 1-x 3) (x 0+x 2-x 1) (x 0+x 1-x 3) (x 0+x 1-x 2) (x 0+x 2-x 3) (x 2+x 1-x 4) (x 2+x 1-x 0) (x 2+x 2-0)=0 at h5
  have h6 := observed_minor p x seen 0 1 4 5 3 4 5
  change det9 (x 0+x 1-x 2) (x 0+x 1-x 3) (x 0+x 2-x 1) (x 1+x 1-x 2) (x 1+x 1-0) (x 1+x 2-x 0) (x 2+x 1-x 4) (x 2+x 1-x 0) (x 2+x 2-0)=0 at h6
  have h7 := observed_minor p x seen 0 2 4 5 3 4 5
  change det9 (x 0+x 1-x 3) (x 0+x 1-x 2) (x 0+x 2-x 3) (x 1+x 1-x 2) (x 1+x 1-0) (x 1+x 2-x 0) (x 2+x 1-x 4) (x 2+x 1-x 0) (x 2+x 2-0)=0 at h7
  simp only [det9] at h0 h1 h2 h3 h4 h5 h6 h7
  have impossible : 6*(x 1-x 0)*(x 3-x 2)*(x 4-x 1)=0 := by
    linear_combination h0 - 2*h1 + h2 - h3 + h4 - h5 + h6 - 2*h7
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (6:ℝ)≠0) (sub_ne_zero.mpr (distinct.ne (by decide : (1:Fin 5)≠0)))) (sub_ne_zero.mpr (distinct.ne (by decide : (3:Fin 5)≠2)))) (sub_ne_zero.mpr (distinct.ne (by decide : (4:Fin 5)≠1)))) impossible

theorem no_word_001121033304414 (p : Fin 6 → Plane) (x : Fin 5 → ℝ)
    (distinct : Function.Injective x) (nonzero : ∀ c,x c≠0)
    (seen : ∀ i j,sqDist (p i) (p j)=value 18451638821440 x i j) : False := by
  have h0 := observed_minor p x seen 1 0 2 5 2 3 5
  change det9 (x 0+x 1-x 0) (x 0+x 0-x 1) (x 0+x 3-x 2) (x 1+x 1-0) (x 1+x 0-x 3) (x 1+x 3-x 4) (x 3+x 1-x 4) (x 3+x 0-x 1) (x 3+x 3-0)=0 at h0
  have h1 := observed_minor p x seen 1 0 2 4 3 4 5
  change det9 (x 0+x 0-x 1) (x 0+x 3-x 1) (x 0+x 3-x 2) (x 1+x 0-x 3) (x 1+x 3-x 0) (x 1+x 3-x 4) (x 3+x 0-x 4) (x 3+x 3-0) (x 3+x 3-x 4)=0 at h1
  have h2 := observed_minor p x seen 1 2 3 5 2 4 5
  change det9 (x 1+x 1-0) (x 1+x 3-x 0) (x 1+x 3-x 4) (x 0+x 1-x 3) (x 0+x 3-x 4) (x 0+x 3-x 1) (x 3+x 1-x 4) (x 3+x 3-x 4) (x 3+x 3-0)=0 at h2
  have h3 := observed_minor p x seen 1 0 2 3 0 3 5
  change det9 (x 0+x 0-0) (x 0+x 0-x 1) (x 0+x 3-x 2) (x 1+x 0-x 0) (x 1+x 0-x 3) (x 1+x 3-x 4) (x 0+x 0-x 1) (x 0+x 0-0) (x 0+x 3-x 1)=0 at h3
  have h4 := observed_minor p x seen 1 3 4 5 3 4 5
  change det9 (x 0+x 0-0) (x 0+x 3-x 4) (x 0+x 3-x 1) (x 3+x 0-x 4) (x 3+x 3-0) (x 3+x 3-x 4) (x 3+x 0-x 1) (x 3+x 3-x 4) (x 3+x 3-0)=0 at h4
  have h5 := observed_minor p x seen 1 0 2 4 0 4 5
  change det9 (x 0+x 0-0) (x 0+x 3-x 1) (x 0+x 3-x 2) (x 1+x 0-x 0) (x 1+x 3-x 0) (x 1+x 3-x 4) (x 3+x 0-x 1) (x 3+x 3-0) (x 3+x 3-x 4)=0 at h5
  have h6 := observed_minor p x seen 1 0 2 5 3 4 5
  change det9 (x 0+x 0-x 1) (x 0+x 3-x 1) (x 0+x 3-x 2) (x 1+x 0-x 3) (x 1+x 3-x 0) (x 1+x 3-x 4) (x 3+x 0-x 1) (x 3+x 3-x 4) (x 3+x 3-0)=0 at h6
  have h7 := observed_minor p x seen 1 0 2 4 2 3 4
  change det9 (x 0+x 1-x 0) (x 0+x 0-x 1) (x 0+x 3-x 1) (x 1+x 1-0) (x 1+x 0-x 3) (x 1+x 3-x 0) (x 3+x 1-x 0) (x 3+x 0-x 4) (x 3+x 3-0)=0 at h7
  have h8 := observed_minor p x seen 1 2 3 4 2 3 4
  change det9 (x 1+x 1-0) (x 1+x 0-x 3) (x 1+x 3-x 0) (x 0+x 1-x 3) (x 0+x 0-0) (x 0+x 3-x 4) (x 3+x 1-x 0) (x 3+x 0-x 4) (x 3+x 3-0)=0 at h8
  have h9 := observed_minor p x seen 1 0 2 4 0 2 4
  change det9 (x 0+x 0-0) (x 0+x 1-x 0) (x 0+x 3-x 1) (x 1+x 0-x 0) (x 1+x 1-0) (x 1+x 3-x 0) (x 3+x 0-x 1) (x 3+x 1-x 0) (x 3+x 3-0)=0 at h9
  have h10 := observed_minor p x seen 1 0 2 4 0 3 5
  change det9 (x 0+x 0-0) (x 0+x 0-x 1) (x 0+x 3-x 2) (x 1+x 0-x 0) (x 1+x 0-x 3) (x 1+x 3-x 4) (x 3+x 0-x 1) (x 3+x 0-x 4) (x 3+x 3-x 4)=0 at h10
  have h11 := observed_minor p x seen 1 0 2 3 3 4 5
  change det9 (x 0+x 0-x 1) (x 0+x 3-x 1) (x 0+x 3-x 2) (x 1+x 0-x 3) (x 1+x 3-x 0) (x 1+x 3-x 4) (x 0+x 0-0) (x 0+x 3-x 4) (x 0+x 3-x 1)=0 at h11
  have h12 := observed_minor p x seen 1 0 2 5 2 3 4
  change det9 (x 0+x 1-x 0) (x 0+x 0-x 1) (x 0+x 3-x 1) (x 1+x 1-0) (x 1+x 0-x 3) (x 1+x 3-x 0) (x 3+x 1-x 4) (x 3+x 0-x 1) (x 3+x 3-x 4)=0 at h12
  have h13 := observed_minor p x seen 1 0 2 5 0 3 4
  change det9 (x 0+x 0-0) (x 0+x 0-x 1) (x 0+x 3-x 1) (x 1+x 0-x 0) (x 1+x 0-x 3) (x 1+x 3-x 0) (x 3+x 0-x 2) (x 3+x 0-x 1) (x 3+x 3-x 4)=0 at h13
  have h14 := observed_minor p x seen 1 0 4 5 2 3 4
  change det9 (x 0+x 1-x 0) (x 0+x 0-x 1) (x 0+x 3-x 1) (x 3+x 1-x 0) (x 3+x 0-x 4) (x 3+x 3-0) (x 3+x 1-x 4) (x 3+x 0-x 1) (x 3+x 3-x 4)=0 at h14
  have h15 := observed_minor p x seen 1 0 3 5 2 3 4
  change det9 (x 0+x 1-x 0) (x 0+x 0-x 1) (x 0+x 3-x 1) (x 0+x 1-x 3) (x 0+x 0-0) (x 0+x 3-x 4) (x 3+x 1-x 4) (x 3+x 0-x 1) (x 3+x 3-x 4)=0 at h15
  have h16 := observed_minor p x seen 1 0 3 5 3 4 5
  change det9 (x 0+x 0-x 1) (x 0+x 3-x 1) (x 0+x 3-x 2) (x 0+x 0-0) (x 0+x 3-x 4) (x 0+x 3-x 1) (x 3+x 0-x 1) (x 3+x 3-x 4) (x 3+x 3-0)=0 at h16
  have h17 := observed_minor p x seen 1 0 2 4 2 3 5
  change det9 (x 0+x 1-x 0) (x 0+x 0-x 1) (x 0+x 3-x 2) (x 1+x 1-0) (x 1+x 0-x 3) (x 1+x 3-x 4) (x 3+x 1-x 0) (x 3+x 0-x 4) (x 3+x 3-x 4)=0 at h17
  have h18 := observed_minor p x seen 1 0 2 3 2 3 5
  change det9 (x 0+x 1-x 0) (x 0+x 0-x 1) (x 0+x 3-x 2) (x 1+x 1-0) (x 1+x 0-x 3) (x 1+x 3-x 4) (x 0+x 1-x 3) (x 0+x 0-0) (x 0+x 3-x 1)=0 at h18
  have h19 := observed_minor p x seen 1 2 3 5 3 4 5
  change det9 (x 1+x 0-x 3) (x 1+x 3-x 0) (x 1+x 3-x 4) (x 0+x 0-0) (x 0+x 3-x 4) (x 0+x 3-x 1) (x 3+x 0-x 1) (x 3+x 3-x 4) (x 3+x 3-0)=0 at h19
  have h20 := observed_minor p x seen 1 2 4 5 3 4 5
  change det9 (x 1+x 0-x 3) (x 1+x 3-x 0) (x 1+x 3-x 4) (x 3+x 0-x 4) (x 3+x 3-0) (x 3+x 3-x 4) (x 3+x 0-x 1) (x 3+x 3-x 4) (x 3+x 3-0)=0 at h20
  have h21 := observed_minor p x seen 1 2 4 5 2 4 5
  change det9 (x 1+x 1-0) (x 1+x 3-x 0) (x 1+x 3-x 4) (x 3+x 1-x 0) (x 3+x 3-0) (x 3+x 3-x 4) (x 3+x 1-x 4) (x 3+x 3-x 4) (x 3+x 3-0)=0 at h21
  simp only [det9] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  have impossible : 5610*(x 0)*(x 1)*(x 2-x 1)=0 := by
    linear_combination 1650*h0 - 3000*h1 + 840*h2 + 1749*h3 + 825*h4 - 430*h5 + 1617*h6 - 1045*h7 - 715*h8 + 99*h9 - 1220*h10 + 1845*h11 - 247*h12 - 430*h13 - 3960*h14 + 22*h15 + 1188*h16 - 2390*h17 - 844*h18 + 1800*h19 + 840*h20 + 810*h21
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (5610:ℝ)≠0) (nonzero 0)) (nonzero 1)) (sub_ne_zero.mpr (distinct.ne (by decide : (2:Fin 5)≠1)))) impossible

theorem no_word_0011023342 (p : Fin 5 → Plane) (x : Fin 5 → ℝ)
    (distinct : Function.Injective x) (nonzero : ∀ c,x c≠0)
    (seen : ∀ i j,sqDist (p i) (p j)=value 342688320 x i j) : False := by
  have h0 := observed_minor p x seen 0 1 2 3 2 3 4
  change det9 (x 0+x 0-x 0) (x 0+x 1-x 2) (x 0+x 1-x 3) (x 0+x 0-0) (x 0+x 1-x 3) (x 0+x 1-x 4) (x 1+x 0-x 3) (x 1+x 1-0) (x 1+x 1-x 2)=0 at h0
  have h1 := observed_minor p x seen 0 1 2 4 1 3 4
  change det9 (x 0+x 0-0) (x 0+x 1-x 2) (x 0+x 1-x 3) (x 0+x 0-x 0) (x 0+x 1-x 3) (x 0+x 1-x 4) (x 1+x 0-x 3) (x 1+x 1-x 2) (x 1+x 1-0)=0 at h1
  simp only [det9] at h0 h1
  have impossible : 2*(x 0)*(x 2-x 1)*(x 4-x 2)=0 := by
    linear_combination h0 - h1
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) (nonzero 0)) (sub_ne_zero.mpr (distinct.ne (by decide : (2:Fin 5)≠1)))) (sub_ne_zero.mpr (distinct.ne (by decide : (4:Fin 5)≠2)))) impossible

theorem no_word_0011012230 (p : Fin 5 → Plane) (x : Fin 4 → ℝ)
    (distinct : Function.Injective x) (nonzero : ∀ c,x c≠0)
    (seen : ∀ i j,sqDist (p i) (p j)=value 55083584 x i j) : False := by
  have h0 := observed_minor p x seen 0 1 2 3 2 3 4
  change det9 (x 0+x 0-x 0) (x 0+x 1-x 1) (x 0+x 1-x 2) (x 0+x 0-0) (x 0+x 1-x 2) (x 0+x 1-x 3) (x 1+x 0-x 2) (x 1+x 1-0) (x 1+x 1-x 0)=0 at h0
  have h1 := observed_minor p x seen 0 1 2 4 1 3 4
  change det9 (x 0+x 0-0) (x 0+x 1-x 1) (x 0+x 1-x 2) (x 0+x 0-x 0) (x 0+x 1-x 2) (x 0+x 1-x 3) (x 1+x 0-x 2) (x 1+x 1-x 0) (x 1+x 1-0)=0 at h1
  simp only [det9] at h0 h1
  have impossible : 2*(x 0)*(x 1-x 0)*(x 3-x 1)=0 := by
    linear_combination -h0 + h1
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) (nonzero 0)) (sub_ne_zero.mpr (distinct.ne (by decide : (1:Fin 4)≠0)))) (sub_ne_zero.mpr (distinct.ne (by decide : (3:Fin 4)≠1)))) impossible

end Erdos132.NineCyclePhysical
#print axioms Erdos132.NineCyclePhysical.no_word_001121023401330
#print axioms Erdos132.NineCyclePhysical.no_word_001121033304404
#print axioms Erdos132.NineCyclePhysical.no_word_001120231323240
#print axioms Erdos132.NineCyclePhysical.no_word_001121033304414
#print axioms Erdos132.NineCyclePhysical.no_word_0011023342
#print axioms Erdos132.NineCyclePhysical.no_word_0011012230
