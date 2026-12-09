import PatternRestriction
import Core5608HigherGramPage00
import Core5608HigherGramPage01

namespace Erdos132.Core5608HigherGram

open Erdos132.PatternRestriction Erdos132.ReflectedPattern

theorem Spokes405665.no_realization :
    ¬ Realizable (colour (n := 7) (k := 7) 0x5cf2b626136a1248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Spokes405665.forced p injective x distinct measured
  norm_num at impossible

#print axioms Spokes405665.no_realization

theorem Spokes406556.no_realization :
    ¬ Realizable (colour (n := 7) (k := 7) 0x6aeaba26136a1248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Spokes406556.forced p injective x distinct measured
  norm_num at impossible

#print axioms Spokes406556.no_realization

theorem Spokes415665.no_realization :
    ¬ Realizable (colour (n := 7) (k := 7) 0x5cf2b626536a1248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Spokes415665.forced p injective x distinct measured
  norm_num at impossible

#print axioms Spokes415665.no_realization

theorem Spokes416556.no_realization :
    ¬ Realizable (colour (n := 7) (k := 7) 0x6aeaba26536a1248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Spokes416556.forced p injective x distinct measured
  norm_num at impossible

#print axioms Spokes416556.no_realization

theorem Spokes450660.no_realization :
    ¬ Realizable (colour (n := 7) (k := 7) 0xcf2a227536a1248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Spokes450660.forced p injective x distinct measured
  norm_num at impossible

#print axioms Spokes450660.no_realization

theorem Spokes451661.no_realization :
    ¬ Realizable (colour (n := 7) (k := 7) 0x1cf2a627536a1248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Spokes451661.forced p injective x distinct measured
  norm_num at impossible

#print axioms Spokes451661.no_realization

theorem Spokes456006.no_realization :
    ¬ Realizable (colour (n := 7) (k := 7) 0x60c2ba27536a1248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Spokes456006.forced p injective x distinct measured
  norm_num at impossible

#print axioms Spokes456006.no_realization

theorem Spokes456116.no_realization :
    ¬ Realizable (colour (n := 7) (k := 7) 0x62caba27536a1248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Spokes456116.forced p injective x distinct measured
  norm_num at impossible

#print axioms Spokes456116.no_realization

theorem Spokes460550.no_realization :
    ¬ Realizable (colour (n := 7) (k := 7) 0xaeaa227936a1248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Spokes460550.forced p injective x distinct measured
  norm_num at impossible

#print axioms Spokes460550.no_realization

theorem Spokes465005.no_realization :
    ¬ Realizable (colour (n := 7) (k := 7) 0x50c2b627936a1248) := by
  rintro ⟨p, x, injective, distinct, measured⟩
  have impossible := Spokes465005.forced p injective x distinct measured
  norm_num at impossible

#print axioms Spokes465005.no_realization

end Erdos132.Core5608HigherGram
