"use strict";

// Node.js, no packages. BigInt keeps the mixed family exact at arbitrary size.
function rows(a) {
  const sums = new Map();
  for (let i = 0; i < a.length; i++)
    for (let j = i; j < a.length; j++)
      for (let k = j; k < a.length; k++) {
        const value = a[i]+a[j]+a[k];
        const proper = i !== j && j !== k;
        const row = {ids:[i,j,k], proper, weight:proper ? 6 : i === k ? 1 : 3};
        const earlier = sums.get(value) || [];
        // A witness to failure survives in all supersets, enabling exact pruning.
        if (proper && earlier.some(x => x.proper && x.ids.every(v => !row.ids.includes(v))))
          return null;
        earlier.push(row);
        sums.set(value,earlier);
      }
  return sums;
}
function check(a, triples) {
  const n = a.length;
  const ps = new Map(), ds = new Map();
  for (let i = 0; i < n; i++)
    for (let j = 0; j <= i; j++) {
      const s = a[i]+a[j];
      if (!ps.has(s)) ps.set(s,[]);
      ps.get(s).push([j,i]);
      if (i !== j) {
        const d = a[i]-a[j];
        if (!ds.has(d)) ds.set(d,[]);
        ds.get(d).push([j,i]);
      }
    }
  let k4 = 0, k3 = 0, e2 = 0, e3 = 0, disjointOrdered = 0;
  let repeatedRepeated = 0, repeatedProper = 0;
  const lines = [], edges = new Map();
  for (const pairs of ps.values()) {
    const proper = pairs.filter(([i,j]) => i !== j), r = proper.length;
    k4 += r*(r-1)/2;
    k3 += (pairs.length-r)*r;
    e2 += (pairs.length+r)**2;
    if (r>=5) lines.push(proper);
  }
  for (const pairs of ds.values()) if (pairs.length>=16) lines.push(pairs);
  let accounted = 0, totalArms = 0, maxLine = 0;
  const armPairs = new Set();
  for (const line of lines) {
    maxLine = Math.max(maxLine,line.length);
    totalArms += line.length;
    for (let i = 0; i < line.length; i++) {
      const [x,y] = line[i];
      if ((edges.has(x) && edges.get(x) !== y) || (edges.has(y) && edges.get(y) !== x))
        throw Error("incompatible arms");
      edges.set(x,y); edges.set(y,x);
      for (let j=0; j<i; j++) {
        const pair = [line[i].join(","), line[j].join(",")].sort().join("/");
        if (armPairs.has(pair)) throw Error("two arms shared by multiple classes");
        armPairs.add(pair);
        accounted++;
      }
    }
  }
  const k = edges.size/2;
  if (totalArms>2*k || accounted>k*(k-1)/2 || k4<accounted ||
      4*(k4-accounted)>77*n || 2*k3>13*n) throw Error("pair bound");
  for (const fiber of triples.values()) {
    e3 += fiber.reduce((sum,row) => sum+row.weight,0)**2;
    for (let i=0; i<fiber.length; i++) for (let j=0; j<i; j++) {
      const p=fiber[i],q=fiber[j];
      if (p.ids.some(x => q.ids.includes(x))) continue;
      if (p.proper && q.proper) throw Error("weak-set predicate");
      if (p.proper || q.proper) repeatedProper++; else repeatedRepeated++;
      disjointOrdered += 2*p.weight*q.weight;
    }
  }
  if (2*repeatedProper>25*n*n || repeatedRepeated>15*n*n) throw Error("repetition bound");
  const e2Formula = 2*n*n-n+8*k4+4*k3;
  const e3Shared = 6*n**3-9*n*n+4*n+72*(n-2)*k4+(36*n-60)*k3;
  if (e2 !== e2Formula || e3 !== e3Shared+disjointOrdered) throw Error("Fourier moment identity");
  return {n, k4,k3,e2,e3, repeatedProper,repeatedRepeated,
    classSizes:lines.map(l=>l.length), distinctArms:k, maxLine};
}
function exhaustive(limit) {
  let admissible=0, extensions=0, largest=0;
  function visit(a, next, triples) {
    check(a,triples);
    admissible++;
    largest=Math.max(largest,a.length);
    for (let v=next; v<limit; v++) {
      const b=[...a,v], f=rows(b);
      extensions++;
      if (f) visit(b,v+1,f);
    }
  }
  visit([],0,new Map());
  return {limit,subsets:2**limit,admissible,extensions,largest};
}
function mixedExample(m,n) {
  const a=[-1n,1n];
  let q=10n;
  for (let i=0;i<m;i++) {a.push(-q,q);q*=10n;}
  for (let i=0;i<n;i++) {a.push(q,q+2n);q*=10n;}
  return a.sort((x,y)=>x<y ? -1 : x>y ? 1 : 0);
}
const limit=typeof process==="undefined" ? 20 : Number(process.argv[2] || 20);
const test=mixedExample(24,20), mixedRows=rows(test);
if (!mixedRows) throw Error("constructed mixed example failed weak triple predicate");
const report={exhaustive:exhaustive(limit),mixed:check(test,mixedRows),
  smallInterval:check([0,1,2,3,4,5],rows([0,1,2,3,4,5]))};
if (typeof console !== "undefined") console.log(JSON.stringify(report));
