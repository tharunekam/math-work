// Independent regression checks for polynomial-decision.js.
// Run: node verify-polynomial-decision.js
"use strict";
const solver = require("./polynomial-decision.js");

function insist(test, msg) {
  if (!test) throw new Error(msg);
}

function literalInverse(output, h) {
  let active = Array.from({length: 9}, (_, i) => String(i + 1).repeat(h));
  for (const c of String(output)) {
    const next = [];
    for (const value of active) {
      const last = Number(value[value.length - 1]);
      for (let k = 0; k < 10; k++)
        if (Math.abs(last - k) === Number(c)) next.push(value + k);
    }
    active = next;
  }
  return active.sort();
}

function rat(n, d = 1n) {
  if (!d) throw new Error("zero denominator");
  if (d < 0n) { n = -n; d = -d; }
  let a = n < 0n ? -n : n, b = d;
  while (b) [a, b] = [b, a % b];
  return [n / a, d / a];
}
function sum([a,b], [c,d]) { return rat(a*d + b*c, b*d); }
function prod([a,b], [c,d]) { return rat(a*c, b*d); }
function minus([a,b], [c,d]) { return rat(a*d - b*c, b*d); }
function value(poly, x) { return poly.reduceRight((s,a) => s*x+a, 0n); }

function referenceIdentities(A, B) {
  const d = B.length - 1;
  if (B[0] <= 0n) return [];
  // Inputs to this reference recurrence have small fixed constant coefficients.
  let r0 = 1n;
  while (r0 * r0 < B[0]) r0++;
  if (r0 * r0 !== B[0]) return [];
  const root = [rat(r0)];
  for (let i = 1; i <= d; i++) {
    let cross = rat(B[i]);
    for (let k = 1; k < i; k++) cross = minus(cross, prod(root[k], root[i-k]));
    root.push(prod(cross, rat(1n, 2n*r0)));
  }
  const out = [];
  for (let j = d; j <= 2*d; j++) {
    const r = root.slice(0, Math.floor(j/2) + 1);
    const diff = Array.from({length: 2*d+1}, (_,i) => rat(-(B[i] ?? 0n)));
    for (let a = 0; a < r.length; a++)
      for (let b = 0; b < r.length; b++) diff[a+b] = sum(diff[a+b], prod(r[a],r[b]));
    if (diff.some(([n],i) => i !== j && n !== 0n)) continue;
    const [n,den] = diff[j];
    if (n <= 0n) continue;
    const target = rat(n,den*A);
    const x = target[0].toString(), y = target[1].toString();
    if (!/^10*$/.test(x) || !/^10*$/.test(y)) continue;
    const s = x.length-y.length;
    if (j > d || s >= 1) out.push([j,s]);
  }
  return out;
}

let pathSets=0, literalRadicands=0, exactIdentities=0, positiveInstances=0;
for (let d=1; d<=4; d++) {
  for (let code=0; code<3**d; code++) {
    let c=code;
    const q=[];
    for (let i=0; i<d; i++) { q.push(BigInt([0,1,9][c%3])); c=Math.floor(c/3); }
    q.push(BigInt([1,2,5,9][code%4]));
    const words=q.slice().reverse().map(String);
    for (const [K,h] of [[2,1],[3,3]]) {
      const x=10n**BigInt(K), target=value(q,x), viaBlocks=[];
      for (let leading=1; leading<=9; leading++) {
        for (const path of solver.inversePaths(words,leading)) {
          const emitted=path.map((s,i)=>String(s.emitted).padStart(words[i].length,"0"));
          const m=solver.materialize(words,leading,emitted,K,h);
          const rad=solver.radicand(words,path,leading);
          const expected=rad.A*10n**BigInt(h)*x**BigInt(d)+value(rad.B,x);
          insist(expected===9n*(8n*m+1n),"radicand for literal input");
          viaBlocks.push(String(m));literalRadicands++;
        }
      }
      const literal=literalInverse(target,h);
      insist(JSON.stringify(viaBlocks.sort())===JSON.stringify(literal),"inverse word completeness");
      pathSets++;
    }
  }
}

function compare(A,B) {
  const ref=referenceIdentities(A,B);
  const actual=solver.squareIdentities(A,B).map(o=>[o.j,o.s]);
  insist(JSON.stringify(actual)===JSON.stringify(ref),"Taylor-square identity discrepancy");
  exactIdentities++;return ref;
}
for (const A of [2n,8n,25n,80n,400n,4000n])
  for (const c of [-7n,1n,4n,9n,16n,17n])
    for (const b of [-17n,0n,3n,16n])
      for (const e of [-4n,0n,7n]) {
        compare(A,[c,b]);compare(A,[c,b,e]);compare(A,[c,e,b,e]);
      }
insist(compare(25n,[1n,1n]).some(([j,s])=>j===2&&s===-2),"nonintegral root and negative s");
insist(compare(8n,[1n,4n,-76n]).some(([j,s])=>j===2&&s===1),"j=d, positive initial run");
insist(!compare(10n,[1n,16n,63n]).some(([j])=>j===2),"j=d, negative initial run");

for (const q of [[0,1],[0,18],[0,11,20],[0,55,500]]) {
  const r=solver.decideOutput(q);
  insist(r.status==="INFINITE","known constructive output");
  const Q=q.map(BigInt), d=Q.length-1, words=Q.slice().reverse().map(String);
  for (let K=r.first_certified_K; K<r.first_certified_K+25; K++) {
    const x=10n**BigInt(K), h=(r.j-d)*K+r.s;
    const m=solver.materialize(words,r.leading,r.emitted,K,h);
    const z=solver.isqrt(8n*m+1n);
    insist(z*z===8n*m+1n&&solver.difference(m)===value(Q,x),"positive family replay");
    positiveInstances++;
  }
}
const complete=solver.decideOutput([0,1],true);
insist(complete.status==="INFINITE"&&complete.paths==="17"&&complete.families.length===1,
  "all seventeen inverse paths for Q=X");
const only=complete.families[0];
insist(only.j===2&&only.s===1&&only.leading===2,"complete list for Q=X");
insist(solver.decideOutput([0]).status==="FINITE","constant zero");
insist(solver.decideOutput([0,-1]).status==="FINITE","eventually negative");
insist(solver.decideOutput([3,-1,1]).reason==="borrowed-block theorem","borrowed suffix");
let knownFiniteIndices=0;
for (const d of [1,2,4])
  for (let a=1; a<=4; a++)
    for (let b=-3; b<=3; b++) {
      const q=Array(d+1).fill(1);q[0]=b;q[d]=a;
      insist(solver.decideIndices(q).status==="FINITE","known polynomial index family");
      knownFiniteIndices++;
    }
console.log(JSON.stringify({pathSets,literalRadicands,exactIdentities,positiveInstances,knownFiniteIndices},null,2));
