"use strict";
const fs = require("node:fs");
const path = require("node:path");
const { buildProblem } = require("./replay-orientations.js");

function compareEnvelopes(history, pack, cases) {
  const ranks = new Map(history.R.map(([s, bounds]) => [s.join(","), bounds]));
  const joint = new Map(history.J.map(([p, s, f, deduction]) => [[p,s,f].join("/"), deduction]));
  const sides = new Map(history.D.map(z => [[z.parity,z.S,z.F].join("/"), z.delta]));
  const seen = new Set();
  const tightened = [];
  for (const row of cases) {
    const {p, U, F, loss} = row;
    const grid = buildProblem(pack.data, p, U, F, loss, p);
    for (const mask of [...grid.pair, ...grid.higher]) {
      const support = grid.supports[mask], free = support.filter(q => F.includes(q));
      const key = [p, support, free].join("/");
      if (seen.has(key)) continue;
      seen.add(key);
      const d = free.reduce((a,q) => a*q,1);
      const [r,t] = ranks.get(support.join(","));
      const [ja,jb,jt] = joint.get(key) || [0,0,0];
      const [dx,dy] = sides.get(key) || [0,0];
      const a = r*d-ja, b = r*d-jb, x = t*d-dx, y = t*d-dy;
      const total = Math.min(t*d-jt,x+y);
      const historical = [a+Math.min(total,x),b+Math.min(total,y),a+b+total];
      const vertices = grid.points[mask];
      const current = [Math.max(...vertices.map(v=>v[0])),Math.max(...vertices.map(v=>v[1])),
        Math.max(...vertices.map(v=>v[0]+v[1]))];
      if (current.some((n,i)=>n>historical[i])) tightened.push({p,support,free,historical,current});
    }
  }
  return {distinct_capacity_keys:seen.size,historical_joint_records:joint.size,historical_side_records:sides.size,
    applicable_strict_refinements:tightened};
}
module.exports = { compareEnvelopes };
if (require.main === module) {
  const read = n => JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
  const history = JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  const rows = read("uniform-29-30.json").row_files.flatMap(read);
  const out = compareEnvelopes(history, read("complete-model-inputs.json"), rows);
  const expected = {distinct_capacity_keys:905,historical_joint_records:224,
    historical_side_records:206,applicable_strict_refinements:[]};
  if (JSON.stringify(out)!==JSON.stringify(expected)) throw Error("archival comparison differs");
  console.log(JSON.stringify(out));
}
