import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert/strict';
import {auxPell,auxFilter} from './verify-fixed-height-class.mjs';

const ordinary = auxFilter(), extended = auxFilter(true), math = auxPell();
const rows = [];
for (let h = 3; h <= 51; h += 2) {
  if (h === 5 || h === 7) continue;
  const H = h*h;
  for (let T = 2; T <= 50000; T++) {
    if ((T*T - 1 - 4*H) % (H*H)) continue;
    const row = (h === 3 ? ordinary : extended)(h,T,math);
    if (row.result.length !== 1 || row.result[0][0] !== String(H)) {
      throw Error('Additional positive input in the marked square class on '+h+','+T);
    }
    rows.push(row);
  }
}
const earlier = JSON.parse(readFileSync(new URL('./fixed-height-class.json',import.meta.url),'utf8'));
const pairs = new Set([...earlier,...rows].map(r=>r.h+','+r.T));
if (earlier.length!==201 || rows.length!==1282 || pairs.size!==1483) throw Error('Catalog coverage');
if (process.argv.includes('--emit')) console.log(JSON.stringify(rows,null,2));
else {
  deepStrictEqual(rows,JSON.parse(readFileSync(new URL('./catalog-fixed-extension.json',import.meta.url),'utf8')));
  console.log(JSON.stringify({earlier:earlier.length,extension:rows.length,catalog:pairs.size}));
}
