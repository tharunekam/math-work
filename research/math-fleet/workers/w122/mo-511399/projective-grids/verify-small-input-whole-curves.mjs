import {readFileSync} from 'node:fs';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const catalog = JSON.parse(readFileSync(new URL('small-input-complete-catalog.json',import.meta.url),'utf8'));
const primitive = new Map(catalog.models.map(row => [row.primitive.join(','),row.primitive.map(Number)]));
const proofs = new Map();
for (const [key,abc] of primitive) proofs.set(key,genericCover(abc));
for (const row of catalog.models) {
  const scale = BigInt(row.scale);
  const actual = proofs.get(row.primitive.join(',')).marks
    .map(([x]) => BigInt(x)).filter(x => x%scale===0n).map(x => String(x/scale));
  if (JSON.stringify(actual)!==JSON.stringify(row.marks)) throw Error('Entire-curve input set changed');
}
if (primitive.size!==11 || catalog.models.length!==12) throw Error('Catalog count changed');
console.log(JSON.stringify({rawModels:catalog.models.length,primitiveCurves:proofs.size,proofs:[...proofs.values()]}));
