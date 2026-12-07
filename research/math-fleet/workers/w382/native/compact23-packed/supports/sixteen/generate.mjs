import {emitCover} from '../emit-cover.mjs';

export function generateCoverModules(data) {
  const seed=BigInt(data.seed);
  const spec={
    namespace:'Erdos142Interval90.SixteenFibre',prefix:'SixteenCover',baseModule:'SixteenFibre',
    initialOff:Array.from({length:45},(_,i)=>i).filter(i=>!(seed>>BigInt(i)&1n)),
    masks:data.words.map(w=>String(seed|(BigInt(w)<<45n))),
    conclusion:root=>'\ntheorem covered : Covers seed initialOff := '+root+'\n'+
      '\ntheorem sharp_right_bound {s : Nat → Bool} (free : Free s 90) (known : Known s 90 seed) : rightCount s ≤ 15 := upper covered free known\n'+
      '\ntheorem all_right_maximizers {s : Nat → Bool} (free : Free s 90) (known : Known s 90 seed) :\n    rightCount s = 15 ↔ ∃ w ∈ words, sameRight s w := equality_iff covered free known\n'+
      '\n#print axioms covered\n#print axioms sharp_right_bound\n#print axioms all_right_maximizers\n#print axioms realizes\n#print axioms different_right_masks\n'
  };
  return emitCover(data,spec);
}
