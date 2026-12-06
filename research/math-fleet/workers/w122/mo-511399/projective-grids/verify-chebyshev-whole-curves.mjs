import {readFileSync} from 'node:fs';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const receipt = JSON.parse(readFileSync(new URL('./chebyshev-two-whole-curves.json',import.meta.url),'utf8'));
const proofs = [];
for (const expected of receipt.proofs) {
  const proof = genericCover(expected.abc);
  if (JSON.stringify(proof.marks)!==JSON.stringify(expected.marks)) {
    throw Error('Complete input set changed for '+expected.abc.join(','));
  }
  proofs.push(proof);
}
console.log(JSON.stringify({completeCurves:proofs.length,proofs}));
