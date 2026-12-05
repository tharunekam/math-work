"use strict";
const fs = require("node:fs");
const {DegreeReader} = require("./47-degree-replay.cjs");
const packet = fs.readFileSync("47-degree-v2.lean", "utf8");
const cuts = JSON.parse(fs.readFileSync("47-degree-v2-cursors.json"));
const reader = new DegreeReader(packet, cuts);
const start = {level:45, b:47, c:1, D:"268435456", X:[13,19,31,43,47]};
const work = [[start, null, start.X]];
const thresholds = [2097152n, 23068673n, 100000000n, 1000000000n, 10000000000n];
const bins = thresholds.map(bound => ({bound:String(bound), rows:0, nodes:0}));
const windows = [0, 1, 4, 16, 64].map(cap => ({cap, windows:0, cleared:0, tested:0, nodes:0}));
const period = 6291456n, first = 4194305n;
let visited = 0, nonterminals = 0, active = 0, nodesTotal = 0;
function count(xs, i, p, hi) {
  if (i === xs.length) return 1;
  const next = p*xs[i];
  return 1 + count(xs,i+1,p,hi) + (6n*next-1n<=hi ? count(xs,i+1,next,hi) : 0);
}
while (work.length) {
  const [state, parent, native] = work.pop();
  const row = reader.step(state, parent);
  visited++;
  if (row.terminal) continue;
  nonterminals++;
  if (state.c === 0) {
    const xs = native.map(BigInt), H = BigInt(row.H), z = BigInt(row.z);
    const hi = H > z-1n ? H : z-1n, lo = z < BigInt(state.b)+1n ? z : BigInt(state.b)+1n;
    if (hi >= 2097152n) {
      const nodes = count(xs, 0, 1n, hi);
      active++; nodesTotal += nodes;
      for (let i=0;i<bins.length;i++) if (hi<thresholds[i]) {bins[i].rows++;bins[i].nodes+=nodes;}
      const q0 = lo<=first ? first : first + ((lo-first+period-1n)/period)*period;
      const size = hi<q0 ? 0n : 1n+(hi-q0)/period;
      if (size<=64n) {
        const all = xs.reduce((a,b)=>a*b,1n);
        let clear=true, tested=0;
        for (let q=q0;q<=hi;q+=period) {
          tested++;
          // A subset product divides the product of every labeled factor.
          // The first three admissible integers are always composite.
          if (q<=16777217n) continue;
          if (all%((q+1n)/6n)===0n) {clear=false; break;}
        }
        for (const w of windows) if (size<=BigInt(w.cap)) {
          w.windows++; w.tested+=tested;
          if (clear) {w.cleared++; w.nodes+=nodes;}
        }
      }
    }
  }
  for (let i=row.children.length-1;i>=0;i--) {
    const child=row.children[i], keep=new Set(child.X.map(String));
    const order = state.c!==0 ? child.X : [child.b,...native.filter(x=>String(x)!==String(child.b)&&keep.has(String(x))).reverse()];
    work.push([child,row.z,order]);
  }
}
console.log(JSON.stringify({visited,nonterminals,active,nodesTotal,bins,windows,final:reader.position()}));
