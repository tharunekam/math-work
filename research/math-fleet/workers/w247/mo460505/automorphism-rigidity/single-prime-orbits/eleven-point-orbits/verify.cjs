#!/usr/bin/env node
'use strict';
const assert = require('node:assert/strict');
const planes = [[[0,1,2],[0,3,4],[0,5,6],[0,7,8],[0,9,10],[0,11,12],[1,3,5],[3,7,9],[2,3,11],[3,6,8],[3,10,12],[2,4,6],[2,5,7],[2,8,10],[2,9,12],[1,6,9],[6,7,12],[6,10,11],[4,5,10],[1,7,10],[4,7,11],[4,8,9],[1,4,12],[1,8,11],[5,8,12],[5,9,11]],[[0,1,2],[0,3,4],[0,5,6],[0,7,8],[0,9,10],[0,11,12],[2,3,5],[1,3,7],[1,9,11],[1,10,12],[1,4,5],[1,6,8],[3,6,9],[3,8,12],[3,10,11],[5,7,10],[5,8,11],[5,9,12],[2,7,9],[4,8,9],[2,8,10],[4,6,10],[2,4,11],[2,6,12],[4,7,12],[6,7,11]]];
const mod = x => (x % 11 + 11) % 11;
function subsets(n, k, f) {
  const a = [];
  function visit(first) {
    if (a.length === k) { f(a.slice()); return; }
    for (let i = first; i < n; i++) { a.push(i); visit(i+1); a.pop(); }
  }
  visit(0);
}
function differences(a) {
  const v = Array(11).fill(0);
  for (const x of a) for (const y of a) if (x !== y) v[mod(y-x)]++;
  return v;
}
function affine(a) {
  const out = new Set();
  for (let h=1; h<11; h++) for (let t=0; t<11; t++) {
    out.add(a.map(x=>mod(h*x+t)).sort((x,y)=>x-y).join(','));
  }
  return out;
}
function operation(n, lines) {
  const T = Array.from({length:n}, () => new Int16Array(n).fill(-1));
  for (const r of lines) for (let i=0; i<3; i++) for (let j=0; j<i; j++) {
    const a=r[i], b=r[j], c=r[3-i-j];
    if (a===b || a===c || b===c || (T[a][b]>=0 && T[a][b]!==c)) return null;
    T[a][b]=T[b][a]=c;
  }
  return T;
}
function close(T, seed, limit) {
  const a=seed.slice();
  for(let i=0;i<a.length;i++) for(let j=0;j<i;j++) {
    const c=T[a[i]][a[j]];
    if(c>=0 && !a.includes(c)) { a.push(c); if(a.length===limit) return a; }
  }
  return a;
}
const tripleClass=affine([0,1,3]), D=[0,1,2,4,7], differenceClass=affine(D);
let sidonTriples=0, differenceSets=0;
subsets(11,3,A=>{if(differences(A).every(v=>v<=1)){assert(tripleClass.has(A.join(',')));sidonTriples++;}});
subsets(11,5,A=>{if(differences(A).slice(1).every(v=>v===2)){assert(differenceClass.has(A.join(',')));differenceSets++;}});
const axisLines=Array.from({length:11},(_,t)=>[0,1,3].map(x=>mod(x+t)));
const forcedArcClosure=close(operation(11,axisLines),[0,1,2],11);
assert.equal(forcedArcClosure.length,11);
const pairs=Array.from({length:6},()=>[]);
for(let i=0;i<5;i++) for(let j=0;j<5;j++) if(i!==j) {
  const d=mod(D[j]-D[i]);
  if(d<=5) pairs[d].push([i,j]);
}
const gaps=pairs.slice(1).map(([[i,j],[k,l]])=>Math.min(mod(D[k]-D[i]),mod(D[i]-D[k])));
assert.deepEqual(gaps.slice().sort((a,b)=>a-b),[1,2,3,4,5]);
function verifyLocal(lines) {
  const T=operation(13,lines);
  assert(T && T.every((r,i)=>Array.from(r).every((x,j)=>i===j || x>=0)));
  const count={orderedMarkings:0,arcs:0,targetDegrees:0,compatiblePhases:0,consistentTables:0,forcedFourteen:0};
  const X=[], used=new Uint8Array(13);
  function visit() {
    if(X.length<5) {
      for(let i=0;i<13;i++) if(!used[i]) {
        used[i]=1; X.push(i); visit(); X.pop(); used[i]=0;
      }
      return;
    }
    count.orderedMarkings++;
    const graph=Array.from({length:13},()=>[]);
    for(let d=1;d<=5;d++) {
      const [[i,j],[k,l]]=pairs[d], a=T[X[i]][X[j]], b=T[X[k]][X[l]];
      if(used[a] || used[b]) return;
      graph[a].push([b,mod(D[k]-D[i])]); graph[b].push([a,mod(D[i]-D[k])]);
    }
    count.arcs++;
    if(graph.filter(a=>a.length===2).length!==3 || graph.filter(a=>a.length===1).length!==4) return;
    count.targetDegrees++;
    const V=Array(13).fill(-1), fiberSizes=[];
    for(let i=0;i<5;i++) V[X[i]]=D[i];
    let fiber=0;
    for(let i=0;i<13;i++) if(V[i]<0) {
      fiber++;
      const queue=[i]; V[i]=11*fiber;
      for(let j=0;j<queue.length;j++) for(const [b,d] of graph[queue[j]]) {
        const v=11*fiber+mod(V[queue[j]]+d);
        if(V[b]<0) { V[b]=v; queue.push(b); }
        else if(V[b]!==v) return;
      }
      fiberSizes.push(queue.length);
    }
    if(fiberSizes.sort().join(',')!=='1,2,2,3' || new Set(V).size!==13) return;
    count.compatiblePhases++;
    const developed=[];
    for(let h=0;h<11;h++) for(const row of lines) {
      developed.push(row.map(i=>11*Math.floor(V[i]/11)+mod(V[i]+h)));
    }
    const op=operation(55,developed);
    if(!op) return;
    count.consistentTables++;
    for(let i=0;i<55;i++) for(let j=0;j<i;j++) for(let k=0;k<j;k++) {
      if(close(op,[i,j,k],14).length===14) { count.forcedFourteen++; return; }
    }
    throw Error('surviving marking '+X);
  }
  visit();
  assert.equal(count.consistentTables,count.forcedFourteen);
  return count;
}
const results=planes.map(verifyLocal);
assert.deepEqual(results.map(r=>r.forcedFourteen),[600,780]);
process.stdout.write(JSON.stringify({sidonTriples,differenceSets,forcedArcClosure,gaps,results},null,2)+'\n');
