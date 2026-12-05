import Vieta
import Recurrence

namespace MO511399.Descent
open Vieta Recurrence

def primitive (a b c : Int) : Prop :=
  ∀ d : Int, 0 < d → d ∣ a → d ∣ b → d ∣ c → d = 1

inductive Tree (k : Int) : Int → Int → Int → Prop
  | seed : Tree k 1 1 (k+4)
  | swap₁₂ : Tree k a b c → Tree k b a c
  | swap₂₃ : Tree k a b c → Tree k a c b
  | mutate : Tree k a b c → Tree k a b (k*a*b+2*a+2*b-c)

theorem sorted_descent {a b c k : Int}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hp : primitive a b c) (h : delta a b c = k*a*b*c) :
    Tree k a b c := by
  by_cases heq : a = b
  · subst b
    have hc := terminal_pair (show 0 < c by omega) h
    have h1 := hp a ha (Int.dvd_refl a) (Int.dvd_refl a) ⟨k*a+4,hc⟩
    subst a
    simpa [hc] using (Tree.seed (k := k))
  · let t := k*a*b+2*a+2*b-c
    have ⟨ht, htb⟩ := mutation_decreases ha (show a < b by omega) hbc h
    have hp' : primitive a b t := by
      intro d hd da db dt
      exact hp d hd da db ((common_divisor_preserved (k := k) da db).mpr dt)
    have h' : delta a b t = k*a*b*t := mutation_preserves h
    have ht' : Tree k a b t := by
      by_cases hta : t ≤ a
      · have p : primitive t a b := fun d hd dt da db => hp' d hd da db dt
        have s : delta t a b = k*t*a*b := by unfold delta at *; grind
        exact (sorted_descent ht hta hab p s).swap₁₂.swap₂₃
      · have p : primitive a t b := fun d hd da dt db => hp' d hd da db dt
        have s : delta a t b = k*a*t*b := by unfold delta at *; grind
        exact (sorted_descent ha (show a ≤ t by omega) (show t ≤ b by omega) p s).swap₂₃
    have out := ht'.mutate
    have : k*a*b+2*a+2*b-t = c := by dsimp [t]; omega
    rwa [this] at out
termination_by (a+b+c).toNat
decreasing_by all_goals dsimp [t] at *; omega

def additive (i j l : Nat) : Prop :=
  i+j=l ∨ j+l=i ∨ l+i=j

def coprimeIndices (i j l : Nat) : Prop :=
  ∀ d, d ∣ i → d ∣ j → d ∣ l → d ∣ 1

def indexed (k a b c : Int) : Prop :=
  ∃ i j l : Nat, slope k i = a ∧ slope k j = b ∧ slope k l = c ∧
    additive i j l ∧ coprimeIndices i j l

theorem div_third {i j l d : Nat} (h : additive i j l)
    (hi : d ∣ i) (hj : d ∣ j) : d ∣ l := by
  obtain h | h | h := h
  · rw [← h]
    exact Nat.dvd_add hi hj
  · rw [show l = i-j by omega]
    exact Nat.dvd_sub hi hj
  · rw [show l = j-i by omega]
    exact Nat.dvd_sub hj hi

theorem next_index (k : Int) {i j l : Nat} (hi : additive i j l) :
    ∃ p, additive i j p ∧
      slope k p = k*slope k i*slope k j+2*slope k i+2*slope k j-slope k l := by
  obtain hi | hi | hi := hi
  · subst l
    by_cases hj : j ≤ i
    · obtain h : (i-j)+j=i := by omega
      have s := index_mutation k (i-j) j
      rw [h] at s
      exact ⟨i-j, Or.inr (Or.inl (by omega)), by grind⟩
    · obtain h : (j-i)+i=j := by omega
      have s := index_mutation k (j-i) i
      rw [h, Nat.add_comm j i] at s
      exact ⟨j-i, Or.inr (Or.inr (by omega)), by grind⟩
  · have s := index_mutation k l j
    rw [show l+j=i by omega] at s
    exact ⟨i+j, Or.inl rfl, by grind⟩
  · have s := index_mutation k l i
    rw [hi, Nat.add_comm j i] at s
    exact ⟨i+j, Or.inl rfl, by grind⟩

theorem tree_indexed {a b c k : Int} (h : Tree k a b c) : indexed k a b c := by
  induction h with
  | seed =>
    refine ⟨1,1,2,initial_one _,initial_one _,?_,Or.inl rfl,?_⟩
    · have h := recurrence k 0
      rw [initial_zero, initial_one] at h
      grind
    · exact fun _ h _ _ => h
  | swap₁₂ _ ih =>
    obtain ⟨i,j,l,ha,hb,hc,hs,hp⟩ := ih
    refine ⟨j,i,l,hb,ha,hc,?_,fun d hj hi hl => hp d hi hj hl⟩
    unfold additive at *
    omega
  | swap₂₃ _ ih =>
    obtain ⟨i,j,l,ha,hb,hc,hs,hp⟩ := ih
    refine ⟨i,l,j,ha,hc,hb,?_,fun d hi hl hj => hp d hi hj hl⟩
    unfold additive at *
    omega
  | mutate _ ih =>
    obtain ⟨i,j,l,ha,hb,hc,hs,hp⟩ := ih
    obtain ⟨p,hs',hp'⟩ := next_index k hs
    exact ⟨i,j,p,ha,hb,by simpa only [ha,hb,hc] using hp',hs',
      fun d hi hj _ => hp d hi hj (div_third hs hi hj)⟩

theorem indexed_descent {a b c k : Int}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hp : primitive a b c) (h : delta a b c = k*a*b*c) :
    indexed k a b c := tree_indexed (sorted_descent ha hab hbc hp h)

#print axioms sorted_descent
#print axioms indexed_descent
end MO511399.Descent
