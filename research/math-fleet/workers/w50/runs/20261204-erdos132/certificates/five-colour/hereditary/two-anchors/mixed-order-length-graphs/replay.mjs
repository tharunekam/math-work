import { readFileSync } from 'node:fs';
import { deepStrictEqual } from 'node:assert';
import { audit, phaseGraph } from './exact-stars.mjs';
const expected = JSON.parse(readFileSync(new URL('./finite-receipts.json', import.meta.url), 'utf8'));
for (const row of expected) {
  const { interval, polynomial } = phaseGraph(row.n).arch;
  const fans = audit(row.n);
  deepStrictEqual({ n: row.n, fans, interval, polynomial }, row);
  if (fans.some(({fan,leaves}) => leaves < fan.length - 2)) throw Error('leaf deficit');
  console.log(JSON.stringify({order:row.n, fanCount:fans.length, maxDegree:Math.max(...fans.map(x=>x.fan.length)), status:'passed'}));
}
