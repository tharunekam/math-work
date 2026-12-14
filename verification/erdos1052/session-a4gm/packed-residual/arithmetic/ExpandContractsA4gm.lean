import lemmas.E1052SessionA4gm.Expand

example (word : Nat) :
    WitegNumericInstructions.expand word % 9 =
      if word.testBit 0 then 8 else if word.testBit 1 then 1 else 0 :=
  E1052SessionA4gm.expand_mod_nine word

example (word : Nat) :
    WitegNumericInstructions.expand word / 9 =
      WitegNumericInstructions.expand
        (word >>> (if word.testBit 0 then 1 else 2)) :=
  E1052SessionA4gm.expand_div_nine word

example (word : Nat) :
    WitegNumericInstructions.expand word =
      (if word.testBit 0 then 8 else if word.testBit 1 then 1 else 0) +
        9 * WitegNumericInstructions.expand
          (word >>> (if word.testBit 0 then 1 else 2)) :=
  E1052SessionA4gm.expand_step word

example : WitegNumericInstructions.expand 0 = 0 :=
  E1052SessionA4gm.expand_zero

#print axioms E1052SessionA4gm.expand_zero
#print axioms E1052SessionA4gm.expand_step
#print axioms E1052SessionA4gm.digit_lt_nine
#print axioms E1052SessionA4gm.expand_mod_nine
#print axioms E1052SessionA4gm.expand_div_nine
