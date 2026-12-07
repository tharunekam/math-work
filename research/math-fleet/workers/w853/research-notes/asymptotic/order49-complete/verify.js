'use strict';
const GOAL = 1193333115437n;
function check(condition, label) {
  if (!condition) throw new Error(label);
}
function strict(lower) {
  return Number.isSafeInteger(lower) && BigInt(lower) * 100000n > GOAL;
}
function scanCells(cells, name) {
  let start = 0, minimum = Infinity;
  for (const c of cells) {
    const [a,b,value,,pass] = c;
    check(Number.isSafeInteger(a) && Number.isSafeInteger(b) && a === start && b > a && pass === true && strict(value), name + ' at ' + start);
    start = b;
    minimum = Math.min(minimum, value);
  }
  check(start === 668213, name + ' domain endpoint');
  return minimum;
}
function allCases(evidence, read) {
  const rows = [], dims = [16,16,16,76,46];
  for (let L = 2; L <= 138; L += 2) {
    const m = evidence[L], r = read(m);
    check(r.n === 49 && r.L === L, 'wrong identity at ' + L);
    let detail;
    if (L <= 30) {
      check(r.covered && (L <= 22 ? r.method === 'coarse' : r.method === 'priced' && r.comparison.failures.length === 0), 'initial comparator');
      detail = r.method;
    } else if (L <= 34) {
      check(r.closure.covered && r.closure.leaves === r.leaves && BigInt(r.closure.minimum) > 0n, 'graph tangent');
      detail = {leaves:r.leaves, minimumTangentMargin:r.closure.minimum};
    } else if (L <= 38) {
      check(r.complete === true && !r.pending.length && r.firstUnresolved === null, 'graph state closure');
      detail = {graph:r.graph,stage:r.stage};
    } else if (L === 40 || L === 62) {
      check(r.original === r.verified && !r.remaining.length && r.stage1Passed+r.stage2Passed === r.original, 'two-stage graph');
      detail = {occurrences:r.original};
    } else if ([42,56,58,60].includes(L)) {
      check(r.wholeEnergy && r.first+r.second === r.words && strict(r.minPassingTenMillionths), 'graph scope');
      detail = {occurrences:r.words, minimum:r.minPassingTenMillionths};
    } else if (L === 44) {
      check(r.intervals===20 && r.cells.length===20 && r.remaining===0 && r.stage1Passed+r.stage2Passed===r.wordOccurrences && strict(r.minLowerTimes1e7), 'twenty graphs');
      detail = {occurrences:r.wordOccurrences,visits:r.graphVisits,minimum:r.minLowerTimes1e7};
    } else if (L <= 54) {
      const cells = r.groups.flatMap(g=>g.cells).map(c=>{
        if (Array.isArray(c)) return c;
        check(c.ok && (!c.branches || (c.branches[0].floor === c.v[2] && c.branches.at(-1).cap === null && c.branches.every((b,i,v)=>b.out[4] && strict(b.out[2]) && (i===0 || v[i-1].cap===b.floor)) && Math.min(...c.branches.map(b=>b.out[2]))===c.lower)), 'raw gradient bins');
        return [c.v[0],c.v[1],c.lower,null,c.ok];
      });
      const min = scanCells(cells, 'spectral-energy '+L);
      check(r.failed===0 && (r.range||r.remaining).length===0 && r.passed===cells.length && cells.length===dims[(L-46)/2] && r.groups.length===16 && min===(r.floor??r.minimum), 'spectral minima');
      detail={leaves:cells.length,minimum:min,marginTrillionths:String(BigInt(min)*100000n-GOAL)};
    } else if (L === 64) {
      check(r.count===0 && r.stats.every(x=>x.leaves===0 && x.n===49 && x.L===L), 'empty terminal set');
      detail = {visits:r.stats.reduce((s,x)=>s+x.visits,0)};
    } else {
      const v = r.comparison || r;
      if(r.comparison) check(r.covered && r.method==='direct','finite direct wrapper');
      check(v.n===49 && v.L===L && BigInt(v.goal)===GOAL && v.loRaw===0 && v.max===668213 && !v.missing.length,'direct domain');
      const lower=scanCells(v.cells, 'direct-energy '+L);
      check(lower===v.lower,'direct minimum');
      detail={cells:v.cells.length,minimum:lower};
    }
    rows.push({L,detail});
  }
  const h=read(evidence[140]), shelves=h.shelves.shelves;
  check(h.order===49 && BigInt(h.naturalUpper)===GOAL && 140000>=58*49*49,'first high endpoint');
  let edge=58;
  for(const s of shelves) {
    check(s.lo===edge && s.cap>s.lo && strict(Math.round(s.adjustedLower*1e7)),'weighted shelf');
    edge=s.cap;
  }
  check(edge===126,'weighted transition');
  for(const c of [...h.capacity.shelves].sort((x,y)=>x.lo-y.lo)) {
    check(c.lo===edge && c.cap>edge && c.worstOrder===49,'capacity shelves');
    edge=c.cap;
  }
  check(edge===180 && h.reflection.n===49 && h.reflection.finalThreshold===432 && 432000<=edge*49*49,'last high endpoint');
  return {n:49,finiteEnergyClasses:rows.length,finiteEnergies:[2,138],highEnergyFrom:140,naturalUpperTrillionths:String(GOAL),unresolved:[],rows};
}
module.exports={allCases};
