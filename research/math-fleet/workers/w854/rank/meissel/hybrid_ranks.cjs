"use strict";

function buildHybrid(wide, intervalData, meissel) {
  const oldRows = new Map();
  for (const m of wide.matchAll(/^def r(\d+) : List \(ℕ × ℕ\) := \[([^\n]*)\]$/gm)) {
    oldRows.set(+m[1], [...m[2].matchAll(/\((\d+),(\d+)\)/g)].map(p => [+p[1], +p[2]]));
  }
  const oldBlocks = [...wide.matchAll(/^theorem b(\d+) : Good \d+ r\d+ := seal (\d+) (\d+) (\d+) (\d+)/gm)]
    .map(m => ({index: +m[1], start: +m[2], size: +m[3], cut: +m[4], count: +m[5], rows: oldRows.get(+m[1])}));
  if (oldBlocks.length !== 159) throw Error("Expected the 159 certified-source windows");
  const primeCut = intervalData.primeCut;
  const odds = x => Math.floor((x+1)/2);
  const seedRows = meissel.anchors_64.map(row => {
    const info = meissel.all_817.find(q => q.x === row.x);
    return {x: row.x, end: odds(row.x), left: odds(row.x-row.preceding_gap), rank: info.rank};
  }).sort((a,b) => a.end-b.end);
  const survivors = new Map([[0,0]]);
  for (const block of oldBlocks) for (const [offset,count] of block.rows) survivors.set(block.start+offset,count);
  const regions = [];
  let previous = 0;
  for (const seed of seedRows) {
    if (seed.left < previous || survivors.get(seed.end) !== seed.rank-primeCut+1) throw Error("Anchor overlap or rank error");
    if (previous < seed.left) regions.push([previous,seed.left]);
    previous = seed.end;
  }
  const maximum = oldBlocks.at(-1).start + oldBlocks.at(-1).size;
  if (previous < maximum) regions.push([previous,maximum]);
  const blocks = [], byPoint = new Map();
  for (const [left,right] of regions) for (const old of oldBlocks) {
    const lo = Math.max(left,old.start), hi = Math.min(right,old.start+old.size);
    if (lo >= hi) continue;
    const count = survivors.get(lo), final = survivors.get(hi);
    if (count === undefined || final === undefined) throw Error("Uncertified cut endpoint");
    const entries = old.rows.map(([p,c]) => [old.start+p,c]).filter(([p]) => lo<p && p<=hi)
      .map(([p,c])=>[p-lo,c]);
    if (entries.at(-1)?.[0] !== hi-lo) entries.push([hi-lo,final]);
    let end = 0;
    for (const [p,c] of entries) {
      if (p<=end || p-end>524286) throw Error("Unsupported popcount span");
      byPoint.set(lo+p,{index:blocks.length,offset:p,count:c});
      end=p;
    }
    const cut=old.cut;
    if (cut!==24301 && !(cut<=24301 && 24301<=2*lo+1 && 2*hi<cut*cut)) throw Error("Invalid prime cutoff");
    blocks.push({index:blocks.length,lo,hi,cut,count,final,entries});
  }
  const seeds = new Map(seedRows.map(w=>[w.end,w]));
  const earlier = new Map();
  const header = `import WideRanks

/-! Exact W854 ranks conditional on the selected absolute Meissel anchors.
The segment sieve, exact popcount and original attribution are retained in WideRanks and CompactBands.
Every retained interval is checked by the kernel. -/

namespace W854.Hybrid

open ForwardRanks854.Table ForwardRanks854.Bands

theorem anchorToFc {n rank : ℕ} (count : Nat.primeCounting (n-1) = rank)
    (bounds : 24301 ≤ n ∧ n-1 < 24301^2) : F (n/2) = rank+1-2700 := by
  have h := read (n := n) (i := n/2) (c := F (n/2)) rfl ⟨bounds.1,bounds.2,rfl⟩
  rw [← Nat.primeCounting_sub_one, count] at h
  omega

`;
  const pairs=xs=>xs.map(([a,b])=>"("+a+","+b+")").join(",");
  let lean=header+`def anchorRows : List (ℕ × ℕ) := [${pairs(seedRows.map(w=>[w.x,w.rank]))}]

abbrev AnchorCounts := ∀ row ∈ anchorRows, Nat.primeCounting row.1 = row.2

`;
  for (const [i,seed] of seedRows.entries()) {
    seed.name = "a"+i;
    lean+=`theorem ${seed.name} (anchors : AnchorCounts) : F ${seed.end} = ${seed.rank-primeCut+1} :=\n  anchorToFc (n := ${seed.x+1}) (rank := ${seed.rank}) (anchors (${seed.x},${seed.rank}) (by decide)) (by decide)\n\n`;
  }
  for (const b of blocks) {
    const seed=seeds.get(b.lo);
    const start=b.lo===0?"initial":seed?"("+seed.name+" anchors)":earlier.has(b.lo)?"(e"+earlier.get(b.lo)+" anchors)":null;
    if (!start) throw Error("Missing start state "+b.lo);
    lean+=`def r${b.index} : List (ℕ × ℕ) := [${pairs(b.entries)}]\nset_option maxRecDepth 250000 in\ntheorem b${b.index} (anchors : AnchorCounts) : Good ${b.lo} r${b.index} :=\n  wideSeal ${b.lo} ${b.hi-b.lo} ${b.cut} ${b.count} r${b.index} ok${b.cut} (by decide) ${start} (by decide +kernel)\nset_option maxRecDepth 250000 in\ntheorem e${b.index} (anchors : AnchorCounts) : F ${b.hi} = ${b.final} := b${b.index} anchors (${b.hi-b.lo},${b.final}) (by decide)\n\n`;
    earlier.set(b.hi,b.index);
  }
  let checked=0;
  for (const q of intervalData.queries) {
    const row=byPoint.get(q.end),seed=seeds.get(q.end);
    const h=seed?"("+seed.name+" anchors)":row&&row.count===q.val?"(b"+row.index+" anchors ("+row.offset+","+q.val+") (by decide))":null;
    if (!h) throw Error("Missing query "+q.k+"/"+q.iteration);
    lean+=`set_option maxRecDepth 250000 in\ntheorem q${q.k}_${q.iteration} (anchors : AnchorCounts) : Nat.primeCounting' ${q.argument} = ${q.rank} :=\n  read (n := ${q.argument}) ${h} (by decide)\n\n`;
    checked++;
  }
  lean+="end W854.Hybrid\n\n#print axioms W854.Hybrid.anchorToFc\n#print axioms W854.Hybrid.q16_183\n#print axioms W854.Hybrid.q17_169\n#print axioms W854.Hybrid.q18_234\n#print axioms W854.Hybrid.q19_231\n";
  return {lean,seedRows,blocks,regions,checked,oddPositions:blocks.reduce((v,b)=>v+b.hi-b.lo,0)};
}

module.exports = {buildHybrid};

if (require.main === module) {
  const fs = require('node:fs'), path = require('node:path');
  const read = p => fs.readFileSync(path.join(__dirname,p), 'utf8');
  const wide = read('../wide/OeisA247824.conjecture_2.R2.H2.R1.H1.lean');
  const intervals = JSON.parse(read('../intervals.json'));
  const data = JSON.parse(read('all-anchors.json')).certificate;
  const result = buildHybrid(wide, intervals, data);
  if (result.lean !== read('HybridRanks.lean')) throw Error('Generated hybrid ranks differ');
  console.log(JSON.stringify({queries: result.checked, groups: result.blocks.length, odd_positions:result.oddPositions}));
}
