import {emitCover} from '../emit-cover.mjs';

export function generateFullCover(data) {
  return emitCover(data,{
    namespace:'Erdos142Interval90.SixteenFull',prefix:'FullSixteenCover',baseModule:'FullSixteen',
    initialOff:[],masks:data.words,
    conclusion:root=>'\ntheorem covered : Covers seed [] := '+root+'\n'+
      '\ntheorem sharp_total {s : Nat → Bool} (free : Free s 90) (known : Known s 90 seed) : total s ≤ 38 := upper covered free known\n'+
      '\ntheorem all_maximizers {s : Nat → Bool} (free : Free s 90) (known : Known s 90 seed) :\n    total s = 38 ↔ ∃ w ∈ words, sameBoard s w := classify covered free known\n'+
      '\ntheorem sharp_half_sizes {s : Nat → Bool} (free : Free s 90) (known : Known s 90 seed) (size : total s = 38) :\n    left s = 23 ∧ right s = 15 := by\n  obtain ⟨w,mem,eq⟩ := (all_maximizers free known).mp size\n  exact (sizes_of_match mem eq).2\n'+
      '\n#print axioms covered\n#print axioms sharp_total\n#print axioms all_maximizers\n#print axioms sharp_half_sizes\n#print axioms inventory\n#print axioms realizes\n'
  });
}
