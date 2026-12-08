module
prelude
public import Init.Data.Function
public import Init.Data.List.OfFn
public import Init.Data.List.Pairwise
public import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
import Init.Data.Fin.Lemmas
import Init.Data.List.Nat.Pairwise
import Init.Classical
import Init.Omega
import Init.RCases
import Init.ByCases

/-! Counting paired inert-prime obstructions on separated residuals. -/
public section
namespace SunDistinctObstructions

/-- Choose two different obstructions in each row. Row separation makes
this map injective over all row and side choices. -/
theorem paired_injection {ι α : Type} (bad : ι → α → Prop)
    (pair : ∀ i, ∃ a b, a≠b ∧ bad i a ∧ bad i b)
    (separate : ∀ i j p, bad i p → bad j p → i=j) :
    ∃ f : ι × Bool → α, Function.Injective f ∧ ∀ i b, bad i (f (i,b)) := by
  have existsPair (i : ι) : ∃ v : α × α, v.1≠v.2 ∧ bad i v.1 ∧ bad i v.2 := by
    obtain ⟨a,b,ne,ha,hb⟩ := pair i
    exact ⟨(a,b),ne,ha,hb⟩
  let choice (i : ι) := Classical.choose (existsPair i)
  have spec (i : ι) : (choice i).1≠(choice i).2 ∧ bad i (choice i).1 ∧ bad i (choice i).2 :=
    Classical.choose_spec (existsPair i)
  let f (u : ι × Bool) := if u.2 then (choice u.1).2 else (choice u.1).1
  have hit (i : ι) (b : Bool) : bad i (f (i,b)) := by
    cases b with
    | false => exact (spec i).2.1
    | true => exact (spec i).2.2
  refine ⟨f,?_,hit⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have same := separate i j _ (e ▸ hit i a) (hit j b)
  subst j
  cases a <;> cases b
  · rfl
  · exact False.elim ((spec i).1 e)
  · exact False.elim ((spec i).1 e.symm)
  · rfl

private def index {m : Nat} (k : Fin (2*m)) : Fin m × Bool :=
  if h : k.val<m then (⟨k.val,h⟩,false) else (⟨k.val-m,by have := k.isLt; omega⟩,true)

private theorem index_injective {m : Nat} : Function.Injective (@index m) := by
  let unpair (v : Fin m × Bool) := v.1.val+(if v.2 then m else 0)
  have restores (k : Fin (2*m)) : unpair (index k)=k.val := by
    by_cases h : k.val<m
    · simp [unpair,index,h]
    · simp [unpair,index,h]; omega
  intro k l eq
  apply Fin.ext
  exact (restores k).symm.trans ((congrArg unpair eq).trans (restores l))

/-- A pair of actual obstructing factors per residual gives 2m different
inert primes, provided no inert prime can divide two selected residuals.
The input predicate can be instantiated by SunInertCompanion.Obstructs. -/
theorem counted {m : Nat} (r : Fin m → Nat) (prime : Nat → Prop)
    (obstructs : Nat → Nat → Prop)
    (pair : ∀ i, ∃ p q, p≠q ∧ obstructs p (r i) ∧ obstructs q (r i))
    (factor : ∀ p n, obstructs p n → prime p ∧ p%4=3 ∧ p ∣ n)
    (separate : ∀ i j p, prime p → p%4=3 → p ∣ r i → p ∣ r j → i=j) :
    ∃ f : Fin m × Bool → {p : Nat // prime p ∧ p%4=3}, Function.Injective f ∧
      (∀ i b, obstructs (f (i,b)).val (r i)) ∧
      ∃ ps : List Nat, ps.length=2*m ∧ ps.Nodup ∧
        ∀ p∈ps, prime p ∧ p%4=3 ∧ ∃ i, obstructs p (r i) ∧ p ∣ r i := by
  obtain ⟨g,inj,hit⟩ := paired_injection (fun i p => obstructs p (r i)) pair (by
    intro i j p hi hj
    have data := factor _ _ hi
    exact separate i j p data.1 data.2.1 data.2.2 (factor _ _ hj).2.2)
  let f (v : Fin m × Bool) : {p : Nat // prime p ∧ p%4=3} :=
    ⟨g v,(factor _ _ (hit v.1 v.2)).1,(factor _ _ (hit v.1 v.2)).2.1⟩
  let row (k : Fin (2*m)) := g (index k)
  refine ⟨f,fun _ _ eq => inj (congrArg Subtype.val eq),hit,List.ofFn row,List.length_ofFn,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    rw [List.getElem_ofFn,List.getElem_ofFn] at eq
    have keq := index_injective (inj eq)
    exact (Nat.ne_of_lt lt) (congrArg Fin.val keq)
  · intro p hp
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
    have h := hit (index k).1 (index k).2
    have hf := factor _ _ h
    exact ⟨hf.1,hf.2.1,_,h,hf.2.2⟩

end SunDistinctObstructions
