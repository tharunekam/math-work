'use strict';
const {graphOrbits, coverAtMost} = require('./diameter-blocks.cjs');
const {primaryFiveContactExclusion} = require('./primary-five-contact-exclusion.cjs');
const {engine} = require('./primary-five-cover-shell.cjs');

function run() {
  const graphs = graphOrbits(12,9,11);
  let fullActive = 0, coverSixActive = 0, inactive = 0, rejected = 0, wide = 0;
  for (let index = 0; index < graphs.length; index++) {
    const check = primaryFiveContactExclusion(12,graphs[index]);
    if (check.active) fullActive++;
    if (coverAtMost(graphs[index],5)) continue;
    const domains = Array(66).fill(2);
    for (let edge = 0; edge < 5; edge++) domains[edge] = 128;
    if (!check.active) {
      if (!check(domains).ok) throw Error('inactive graph removed');
      inactive++;
      continue;
    }
    coverSixActive++;
    if (check(domains).ok) throw Error('H5 retained');
    rejected++;
    domains[5] = 128;
    if (!check(domains).ok) throw Error('H6 removed');
    wide++;
  }
  if (fullActive !== 21 || coverSixActive !== 10 || inactive !== 30) {
    throw Error('incorrect exclusion scope');
  }
  const solver = engine(12,11,true,false,true,true,false,true,true,true);
  const normal = [];
  for (const index of [755,768,774]) {
    const prepared = solver.prepare(index);
    const initial = prepared.grade({m:12,w:prepared.edges,seed:null});
    if (!initial.ok) throw Error('unexpected initial orbit rejection');
    const candidates = initial.domains.flatMap((mask,edge) => mask & 128 ? [edge] : []);
    let roots = 0;
    const rules = {};
    for (let mask = 0; mask < 1 << candidates.length; mask++) {
      const selected = candidates.filter((_,edge) => mask & (1 << edge));
      if (selected.length !== 5) continue;
      const chosen = new Set(selected);
      const seed = initial.domains.map((domain,edge) => chosen.has(edge) ? 128 : domain & ~128);
      const result = prepared.grade({m:12,w:prepared.edges,seed});
      if (result.ok) throw Error('H5 survives normal engine entry');
      roots++;
      rules[result.rule] = (rules[result.rule] || 0)+1;
    }
    normal.push({i:index,roots,rules});
  }
  if (normal.reduce((sum,row) => sum+row.roots,0) !== 714) throw Error('incomplete H5 roots');
  return {fullActive,coverSixActive,inactive,rejected,wide,normal,failures:0};
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
