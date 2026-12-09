import SevenBits
import SevenObserved
import E19Canonical

namespace E19Seven

/-- A verified row permutation and equality of the thirteen point-column
multisets produce an actual bijection of the labelled incidence systems. -/
theorem incidence_isomorphism (xs : List Nat) (orig : Nat → Nat → Bool)
    (on : Nat → Bool) (model : List Nat) (size : model.length=7)
    (nd : xs.Nodup)
    (leftSupport : ∀ i : Fin 7,∀ x, (if i.val<6 then orig i.val x else on x)=true → x∈xs)
    (rightSupport : ∀ i : Fin 7,∀ x,model[i.val]!.testBit x=true → x∈List.range 13)
    (key : (xs.map (addSeventh (signature orig) on)).Perm (columnsOf model)) :
    ∃ (f g : Nat → Nat), (∀ p,g (f p)=p) ∧ (∀ p,f (g p)=p) ∧
      (∀ i : Fin 7,∀ p,(if i.val<6 then orig i.val p else on p)=true ↔
          model[i.val]!.testBit (f p)=true) ∧
      (∀ p,p∉xs → p∉List.range 13 → f p=p) := by
  let A := fun (i : Fin 7) (p : Nat) => (if i.val<6 then orig i.val p else on p)=true
  let B := fun (i : Fin 7) (p : Nat) => model[i.val]!.testBit p=true
  let decode := fun (m : Nat) (i : Fin 7) => m.testBit i.val=true
  have right : (columnsOf model).Perm ((List.range 13).map (rawColumn model)) := raw_forms _ _ rfl
  have form := (key.trans right).map decode
  have lcode : decode ∘ addSeventh (signature orig) on = E19Incidence.signature A := by
    funext p i
    simp only [Function.comp_apply,addSeventh,decode,E19Incidence.signature,A,seven_actual_bit]
  have rcode : decode ∘ rawColumn model = E19Incidence.signature B := by
    funext p i
    simp only [Function.comp_apply,decode,E19Incidence.signature,B,seven_raw_bit model size]
  rw [List.map_map,List.map_map,lcode,rcode] at form
  exact E19Canonical.represent A B xs (List.range 13) nd List.nodup_range leftSupport rightSupport form

end E19Seven
#print axioms E19Seven.incidence_isomorphism
