"use strict";

const generateMaskBoundChunks = function(original, singletonHelper) {
 const tableEnd=original.indexOf("theorem masks_bounded");
 const remainingStart=original.indexOf("#print axioms masks_bounded");
 if(tableEnd<0||remainingStart<tableEnd)throw Error("Mask-bound source markers missing");
 const definitions=original.slice(0,tableEnd)+"end A154258.TenFactorCertificate\n";
 const files={"TenFactorDataDefinitions.lean":definitions};
 const ranges=[];
 for(let block=0;block<Math.ceil(5148/64);block++){
  const first=block*64,count=Math.min(64,5148-first),last=first+count;
  const suffix=String(block).padStart(3,"0");
  ranges.push({first,last,count,suffix});
  files[`TenFactorMaskBlock${suffix}.lean`]=`import TenFactorMaskBounds

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

theorem masks_bounded_${suffix} (choice : Nat) (lower : ${first} ≤ choice) (upper : choice < ${last}) :
    masks choice ⊆ Finset.range 255 := by
  have checked : maskBlockChecked ${first} ${count} = true := by decide +kernel
  exact mask_subset_of_checked_block ${first} ${count} choice checked lower upper

#print axioms masks_bounded_${suffix}

end A154258.TenFactorCertificate
`;
 }
 const combine=(lo,hi,indent)=>{
  if(hi-lo===1)return "masks_bounded_"+ranges[lo].suffix;
  const mid=Math.floor((lo+hi)/2);
  const padding=" ".repeat(indent);
  return `combine_mask_bounds ${ranges[lo].first} ${ranges[mid].first} ${ranges[hi-1].last}\n${padding}(${combine(lo,mid,indent+2)})\n${padding}(${combine(mid,hi,indent+2)})`;
 };
 files["TenFactorMaskAllBounds.lean"]=ranges.map(r=>`import TenFactorMaskBlock${r.suffix}`).join("\n")+`

namespace A154258.TenFactorCertificate

private theorem combine_mask_bounds (first middle last : Nat)
    (left : ∀ choice, first ≤ choice → choice < middle →
      masks choice ⊆ Finset.range 255)
    (right : ∀ choice, middle ≤ choice → choice < last →
      masks choice ⊆ Finset.range 255) :
    ∀ choice, first ≤ choice → choice < last →
      masks choice ⊆ Finset.range 255 := by
  intro choice lower upper
  by_cases before : choice < middle
  · exact left choice lower before
  · exact right choice (by omega) upper

theorem masks_bounded : ∀ choice < 5148, masks choice ⊆ Finset.range 255 := by
  have all_bounds : ∀ choice, 0 ≤ choice → choice < 5148 →
      masks choice ⊆ Finset.range 255 :=
    ${combine(0,ranges.length,6)}
  intro choice within
  exact all_bounds choice (Nat.zero_le choice) within

#print axioms masks_bounded

end A154258.TenFactorCertificate
`;
 files["FiniteCoverBitsetSingletons.lean"]=singletonHelper;
 let rest=original.slice(remainingStart), replacements=0;
 rest=rest.replace(/(theorem single_bits_(\d+) : positions 5148 singleBits\2 = \{\2\} := by)\n  decide \+kernel/g,(_,head,index)=>{
  replacements++;
  return `${head}\n  change positions 5148 (2 ^ ${index}) = {${index}}\n  exact positions_two_pow 5148 ${index} (by decide)`;
 });
 if(replacements!==84)throw Error("Expected all84 original singleton decisions");
 files["TenFactorData.lean"]=`import TenFactorMaskAllBounds
import FiniteCoverBitsetSingletons

namespace A154258.TenFactorCertificate

open FiniteCoverCertificates FiniteCoverBitsets

set_option maxRecDepth 65000
set_option maxHeartbeats 0

`+rest;
 files["TenFactorSingletonBitsPilot.lean"] = "import FiniteCoverBitsetSingletons\n\nnamespace A154258.FiniteCoverBitsets\n\ntheorem single_bit_zero : positions 5148 1 = {0} := by\n  exact positions_two_pow 5148 0 (by decide)\n\ntheorem single_bit_3665 : positions 5148 (2 ^ 3665) = {3665} := by\n  exact positions_two_pow 5148 3665 (by decide)\n\n#print axioms positions_two_pow\n#print axioms single_bit_zero\n#print axioms single_bit_3665\n\nend A154258.FiniteCoverBitsets\n";
 return {files,ranges,replacements};
};

module.exports = {generateMaskBoundChunks};
