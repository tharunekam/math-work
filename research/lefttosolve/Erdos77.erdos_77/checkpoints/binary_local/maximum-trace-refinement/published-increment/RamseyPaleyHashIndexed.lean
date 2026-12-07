prelude
import RamseyPaleyHashArithmetic
import Init.Data.Function
import Init.Data.Int.Pow
import Init.Data.Fin.Lemmas
import Init.Data.Nat.Lemmas

namespace Erdos77PaleyIndexed

open Erdos77PaleyBase Erdos77PaleyCompression Erdos77PaleyPerfectHash

private def sw {m : Nat} (a b x : Fin m) := if x=a then b else if x=b then a else x
private theorem sw_back {m} (a b x : Fin m) : sw a b (sw a b x)=x := by
  by_cases h : x=a
  · subst x; by_cases e : a=b <;> simp [sw,e]
  · by_cases h' : x=b
    · subst x; simp [sw,h]
    · simp [sw,h,h']
private theorem sw_inj {m} (a b : Fin m) : Function.Injective (sw a b) := by
  intro x y eq
  simpa only [sw_back] using congrArg (sw a b) eq

private theorem missing_four : ∀ a b c d : Fin 5, ∃ z, a≠z ∧ b≠z ∧ c≠z ∧ d≠z := by decide +kernel
private theorem five_cases : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +kernel

theorem hash_injective {m n} (hm : 5≤m) (H : Fin m → Fin n → Fin 5) (hH : FivePerfect H) :
    Function.Injective H := by
  intro a b eq
  apply Classical.byContradiction
  intro hne
  let e (i : Fin 5) : Fin m := ⟨i.val,Nat.lt_of_lt_of_le i.isLt hm⟩
  have inj : Function.Injective e := fun _ _ h => Fin.ext (congrArg (fun j : Fin m => j.val) h)
  let t (i : Fin 5) := sw (e 0) a (e i)
  have ht : Function.Injective t := fun _ _ h => inj (sw_inj _ _ h)
  have h0 : t 0 = a := by simp [t,sw]
  have h1 : t 1 ≠ a := fun h => (by decide : (1:Fin 5) ≠ 0) (ht (h.trans h0.symm))
  let f (i : Fin 5) := sw (t 1) b (t i)
  have f0 : f 0=a := by simp [f,h0,Ne.symm h1,sw,hne]
  have f1 : f 1=b := by simp [f,sw]
  obtain ⟨j,onto⟩ := hH f (fun _ _ h => ht (sw_inj _ _ h))
  let v (i : Fin 5) := H (f i) j
  have he : v 0=v 1 := by simpa only [v,f0,f1] using congrFun eq j
  obtain ⟨z,h0,h2,h3,h4⟩ := missing_four (v 0) (v 2) (v 3) (v 4)
  obtain ⟨i,hi⟩ := onto z
  change v i=z at hi
  rcases five_cases i with h|h|h|h|h <;> subst i
  · exact h0 hi
  · exact h0 (he.trans hi)
  · exact h2 hi
  · exact h3 hi
  · exact h4 hi

private def digits : (n : Nat) → Nat → Fin n → Fin 5
  | 0,_ => Fin.elim0
  | n+1,k => Fin.cases ⟨k%5,Nat.mod_lt _ (by decide)⟩ (digits n (k/5))

private theorem digits_unique (n : Nat) {x y : Nat} (hx : x<5^n) (hy : y<5^n)
    (eq : digits n x=digits n y) : x=y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    have head : x%5=y%5 := congrArg Fin.val (congrFun eq 0)
    have tail : digits n (x/5) = digits n (y/5) := funext (fun i => congrFun eq i.succ)
    have xlt : x/5<5^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [Nat.pow_succ] using hx)
    have ylt : y/5<5^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [Nat.pow_succ] using hy)
    have h := ih xlt ylt tail
    omega

private def msg {m n : Nat} (a : Fin (m*5^n)) : Fin m × (Fin n → Fin 5) :=
  (⟨a.val/5^n,(Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<(5:Nat)))).mpr a.isLt⟩,
   digits n (a.val%5^n))

private theorem msg_inj {m n : Nat} : Function.Injective (@msg m n) := by
  intro a b eq
  have head : a.val/5^n=b.val/5^n := congrArg (fun z => z.1.val) eq
  have tail : a.val%5^n=b.val%5^n := digits_unique n (Nat.mod_lt _ (Nat.pow_pos (by decide : 0<(5:Nat))))
    (Nat.mod_lt _ (Nat.pow_pos (by decide : 0<(5:Nat)))) (congrArg Prod.snd eq)
  apply Fin.ext
  rw [← Nat.div_add_mod a.val (5^n),← Nat.div_add_mod b.val (5^n),head,tail]

private theorem rep_inj : ∀ a b : Fin 5, point a.val = point b.val → a=b := by decide +kernel
private theorem rep_valid : ∀ a : Fin 5, point a.val ∈ outside := by decide +kernel
private theorem cancel : ∀ a b c : Fin 5, 2*a+b=2*a+c → b=c := by decide +kernel

/-- Exactly m·5ⁿ indices, all mapped to distinct pairs of length-n words in the
actual outsider alphabet. Five different indices never lie in the same old-row product. -/
theorem indexed_packing {m n} (hm : 5≤m) (H : Fin m → Fin n → Fin 5) (hH : FivePerfect H) :
    ∃ W : Fin (m*5^n) → (Fin n → Nat) × (Fin n → Nat), Function.Injective W ∧
      (∀ a j, (W a).1 j ∈ outside ∧ (W a).2 j ∈ outside) ∧
      ∀ p q : Fin n → Fin 10, ∀ f : Fin 5 → Fin (m*5^n), Function.Injective f →
        ¬ (∀ i j, (actualRows[(p j).val]?.getD []).contains ((W (f i)).1 j) = true ∧
                 (actualRows[(q j).val]?.getD []).contains ((W (f i)).2 j) = true) := by
  let W (a : Fin (m*5^n)) : (Fin n → Nat) × (Fin n → Nat) :=
    (fun j => point ((msg a).2 j).val,fun j => point (2*(msg a).2 j+H (msg a).1 j).val)
  refine ⟨W,?_,fun _ _ => ⟨rep_valid _,rep_valid _⟩,?_⟩
  · intro a b eq
    have h : (msg a).2=(msg b).2 := funext (fun j => rep_inj _ _ (congrFun (congrArg Prod.fst eq) j))
    have h' (j : Fin n) := rep_inj _ _ (congrFun (congrArg Prod.snd eq) j)
    change ∀ j, 2*(msg a).2 j+H (msg a).1 j=2*(msg b).2 j+H (msg b).1 j at h'
    rw [h] at h'
    exact msg_inj (Prod.ext (hash_injective hm H hH (funext (fun j => cancel _ _ _ (h' j)))) h)
  · intro p q f inj inside
    exact no_five_in_witness_product H hH p q (fun i => msg (f i))
      (fun i j => Bool.and_eq_true_iff.mpr (inside i j)) (fun _ _ h => inj (msg_inj h))

end Erdos77PaleyIndexed
#print axioms Erdos77PaleyIndexed.hash_injective
#print axioms Erdos77PaleyIndexed.indexed_packing
