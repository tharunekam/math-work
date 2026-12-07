import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { verifiedBoards as boards } from '../forbidden/independent.mjs';
import { optimizeSeed } from './optimizer.mjs';
import { demandCut } from './quota-cut.mjs';
const read = name => readFileSync(new URL(name, import.meta.url), 'utf8');
const observed = JSON.parse(read('./observations.json'));
const tape = JSON.parse(read('./pivots.json'));
if (boards.length !== observed.node_count || createHash('sha256').update(tape.join(',')).digest('hex') !== observed.original_tape) throw Error('original board or tape mismatch');
for (const item of observed.quota_cuts) {
  const matches = boards.map(({g}) => demandCut(g, item.depths));
  const hits = matches.filter(Boolean).length;
  const branches = matches.filter((x, i) => x && i + 1 < boards.length && boards[i+1].depth > boards[i].depth).length;
  if (hits !== item.hits || branches !== item.nontrivial) throw Error('quota result mismatch');
  console.log({depths: item.depths, hits, branches});
}
for (const item of observed.subtree_experiments) {
  const {report} = optimizeSeed(boards[0].g, observed.negative_edges, boards, tape, {subtree:item.subtree,limit:45000,rounds:20000,depth:8,seconds:30});
  console.log({subtree:item.subtree, nodes:report.nodes, bounds:report.bounds, explored:report.stats.states});
  if (report.nodes > observed.node_count) throw Error('lost the original witness');
}
