import {affineDirectionMasks,certifyDirections} from "./twenty-one-digit-eleven-lifts.mjs";

const size = 19;
const budget = [0,3,2,2,2];
const {slopes,masks} = affineDirectionMasks(budget);
let complements = 0, excludedByIncrements = 0;
for (const {D} of masks) {
  const result = certifyDirections(size,D);
  complements += result.count;
  excludedByIncrements += result.covered;
  if (result.fail || (result.left || []).length)
    throw Error("unexcluded affine arrangement for " + D.join(","));
}
if (!masks.length || complements !== excludedByIncrements) throw Error("incomplete affine census");
console.log(JSON.stringify({size,budget,slopes:slopes.length,masks:masks.length,
  complements,excludedByIncrements},null,2));
