import Init

/-! Exact modular facts for using all seventeen reverse divisors of the
registered base. The two distinct missing residues and the example with
thirteen nontrivial factors make the exceptional-factor bound sharp in
the local divisor-residue model at conductor 34. -/

namespace SierpinskiReverse34

def bank : List Nat :=
  [4,9,14,34,39,84,119,204,234,364,714,819,884,1989,3094,4284,18564]

theorem bank_shape :
    bank.length=17 ∧ bank.Nodup ∧
    bank.all (fun d => decide (d%5=4 ∧ d ∣ 278460))=true := by
  decide +kernel

theorem every_nonidentity_reaches_minus_one :
    ∀ i : Fin 34, i.val%2=1 → i.val%17≠0 → i.val≠1 →
      (List.range 9).any (fun e => decide ((i.val^e)%34=33))=true := by
  decide +kernel

theorem cofactor_and_complements :
    5*7%34=1 ∧ 7*33%34=27 ∧ 27≠33 ∧ 7^8%34=33 := by
  decide +kernel

/-- Seven copies of 7 and six copies of its inverse 5 multiply to 7.
Every divisor of a product with these prime residues has the indicated
form, and none is −1 modulo 34. -/
theorem thirteen_outside_sharp :
    (7^7*5^6)%34=7 ∧
    ∀ i : Fin 8, ∀ j : Fin 7, (7^i.val*5^j.val)%34≠33 := by
  decide +kernel

#print axioms bank_shape
#print axioms every_nonidentity_reaches_minus_one
#print axioms cofactor_and_complements
#print axioms thirteen_outside_sharp

end SierpinskiReverse34
