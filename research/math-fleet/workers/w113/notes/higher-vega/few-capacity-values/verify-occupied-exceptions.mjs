import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {physicalCensus, replay} from './verify-capacity-profiles.mjs';

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), 'utf8'));
const masks = read('two-level-portfolios.json').residual_supports;
const census = physicalCensus(masks);
const counts = new Map();
for (const [,representative] of census) counts.set(representative,(counts.get(representative) || 0) + 1);
const rows = masks.map(mask => {
  const packet=read('occupied-exceptions/'+mask+'.json');
  deepStrictEqual(packet.kind,'exceptions');
  deepStrictEqual(packet.families.length,1);
  const [family]=packet.families;
  deepStrictEqual([family.host,family.exceptions,family.threshold,family.cap],[mask,4,[41,100],[1999,100000]]);
  return replay(family);
});
const sum = key => rows.reduce((total,row)=>total+row[key],0);
const result={labelled_supports:census.length,distinct_support_graphs:counts.size,
  all_labelled_support_and_exception_choices:rows.reduce((total,row)=>total+counts.get(row.host)*row.physical_exception_sets,0),
  symmetry_representatives:sum('orbits'),leaves:sum('leaves'),pulls:sum('pulled'),splits:sum('splits'),
  exact_controls:sum('controls'),portfolio_terms:sum('terms'),rows};
deepStrictEqual(result,read('occupied-exceptions-replay.json'));
console.log(JSON.stringify(result,null,2));
