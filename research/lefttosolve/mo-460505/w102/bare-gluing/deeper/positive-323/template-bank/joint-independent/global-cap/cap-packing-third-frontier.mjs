// Read an exported set of native rows (see export-full-native-universe.py).
// A fixed signed pair and one selected geometry partition one necessary
// relaxation of the specimen-323 native packing problem.
import {readFileSync, writeFileSync} from 'node:fs';
import {solveCapPacking} from './cap-packing-propagated.mjs';

export function splitCapBranch(pools, fixed, chosen, limit, start, width) {
  if (!(Number.isSafeInteger(limit) && limit > 0 && Number.isSafeInteger(start) && start >= 0 && Number.isSafeInteger(width) && width > 0)) throw Error('invalid range or limit');
  const remaining = pools.filter(([s]) => s !== chosen.support);
  const anchors = [...fixed, chosen];
  const first = solveCapPacking(remaining, anchors, [], {branchIds: [], budget: 1});
  const index = first.compulsory_geometry_support;
  const source = remaining.find(([support]) => support === index)[1];
  const catalogue = new Map();
  for (const row of source) {
    const key = row.space.join(',') + '/' + row.short.join(',');
    if (!catalogue.has(key)) catalogue.set(key, row.id);
  }
  const ordered = Array.from(catalogue.values());
  const selected = ordered.slice(start, start + width);
  const result = solveCapPacking(remaining, anchors, [], {branchIds: selected, budget: limit});
  return {
    fixed: anchors.map(r => [r.support, r.id]),
    compulsory_support: index,
    unfiltered_geometry_count: ordered.length,
    eligible_geometry_count: first.total_inequivalent_root_geometries,
    start,
    end: Math.min(ordered.length, start + width),
    projected_geometry_ids_requested: selected,
    work_limit_per_eligible_geometry: limit,
    outcomes: result.outcomes,
    best_partial_extension: result.best
  };
}

export function fullRows(path) {
  const source = readFileSync(path,'utf8').trim().split(/\r?\n/);
  const rows = Array.from({length:36}, () => new Map());
  for (const line of source) {
    if (!line.trim() || line.startsWith('#')) continue;
    const numbers=line.trim().split(/\s+/).map(Number);
    if (numbers.length !== 28) throw Error('expected support, id, and 13 pairs');
    const [support,id]=numbers, cells=[];
    for (let k=2;k<numbers.length;k+=2) cells.push([numbers[k],numbers[k+1]]);
    cells.sort((a,b)=>a[0]-b[0]);
    if (!rows[support] || rows[support].has(id)) throw Error('unexpected model id');
    const space=cells.map(x=>x[0]), short=cells.filter(x=>x[1]===0).map(x=>x[0]);
    if (new Set(space).size!==13 || short.length!==4) throw Error('invalid host');
    rows[support].set(id,{support,id,space,short,cells});
  }
  return rows;
}

if (process.argv[1] && new URL(import.meta.url).pathname.endsWith('/'+process.argv[1].split('/').at(-1))) {
  const [table, file, bstr, si, ri, first, width, budget, output]=process.argv.slice(2);
  if (!output) throw Error('rows.txt arc.json SECOND THIRD_SUPPORT THIRD_ROW START WIDTH BUDGET output.json');
  const all=fullRows(table),pair=Number(bstr),support=Number(si),id=Number(ri);
  const arc=JSON.parse(readFileSync(file,'utf8'));
  const state=arc.pairs.find(o=>o.support19===pair);
  if (!state || !state.physical_domains.some(([i,ds])=>i===support && ds.includes(id))) throw Error('third signed row outside the pinned domain');
  const pools=state.physical_domains.map(([i,ds])=>[i,ds.map(n=>{
    const row=all[i].get(n);if (!row) throw Error('missing signed row '+i+'/'+n);return row;
  })]);
  const result=splitCapBranch(pools,[all[27].get(10),all[19].get(pair)],all[support].get(id),Number(budget),Number(first),Number(width));
  writeFileSync(output,JSON.stringify(result)+'\n');
}
