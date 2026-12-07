"use strict";

const choose2 = n => n * (n - 1) / 2;
const bits = n => n.toString(2).replace(/0/g, "").length;
const sum = xs => xs.reduce((a, b) => a + b, 0);

function listProfiles(d) {
  const result = [];
  let considered = 0;
  const total = Array(9).fill(0), marked = Array(9).fill(0);
  const first = i => 1 + Math.floor(i / 3), second = i => 1 + i % 3;
  function chooseMarked(i, remaining) {
    if (i === 9) {
      if (remaining !== 0) return;
      considered++;
      const vertices = [];
      for (let j = 0; j < 9; j++) {
        for (let k = 0; k < total[j]; k++) {
          vertices.push({u:first(j), v:second(j), x:k < marked[j]});
        }
      }
      result.push({vertices, counts:[...total], marks:[...marked]});
      return;
    }
    const forbidden = first(i) & second(i) & 1;
    const limit = forbidden ? 0 : Math.min(total[i], remaining);
    for (let k = 0; k <= limit; k++) { marked[i] = k; chooseMarked(i + 1, remaining - k); }
  }
  function chooseCounts(i, remaining, doublesU, doublesV) {
    if (Math.min(doublesU,doublesV) < 0 || Math.max(doublesU,doublesV) > remaining) return;
    if (i === 9) {
      if (remaining === 0) chooseMarked(0, d - 126);
      return;
    }
    for (let k = 0; k <= remaining; k++) {
      total[i] = k;
      chooseCounts(i+1, remaining-k, doublesU-(first(i)===3?k:0), doublesV-(second(i)===3?k:0));
    }
  }
  chooseCounts(0,12,6,6);
  return {considered, result};
}

function pairData(vertices) {
  const pairs = [], index = vertices.map(() => Array(12).fill(-1));
  let capacity = 0, limitU = 0, limitV = 0;
  for (let i = 0; i < 12; i++) for (let j = i + 1; j < 12; j++) {
    const a=vertices[i], b=vertices[j], options=[];
    for (const colour of [1,2]) for (const u of [0,1]) for (const v of [0,1]) {
      if (u && (a.u & b.u & colour)) continue;
      if (v && (a.v & b.v & colour)) continue;
      if (u && v && a.x && b.x) continue;
      options.push({colour, flags:colour+4*u+8*v, slots:u+v,u,v});
    }
    const maximum=Math.max(...options.map(o=>o.slots));
    const losses=[1,2].map(colour=>maximum-Math.max(...options.filter(o=>o.colour===colour).map(o=>o.slots)));
    index[i][j]=index[j][i]=pairs.length;
    pairs.push({optimal:options.filter(o=>o.slots===maximum).map(o=>o.flags), losses, mask:(1<<i)|(1<<j)});
    capacity += maximum;
    limitU += Number(options.some(o=>o.u)); limitV += Number(options.some(o=>o.v));
  }
  return {pairs,index,capacity,limitU,limitV};
}

function forcedTripleBound(data, slack) {
  const incident=Array(66).fill(0);
  let forced=0;
  for(let i=0;i<12;i++) for(let j=i+1;j<12;j++) for(let k=j+1;k<12;k++) {
    const faces=[data.index[i][j], data.index[i][k], data.index[j][k]];
    const [a,b,c]=faces.map(p=>data.pairs[p].optimal);
    if(a.some(x=>b.some(y=>c.some(z=>(x&y&z)===0)))) continue;
    forced++;
    for(const p of faces) incident[p]++;
  }
  incident.sort((a,b)=>b-a);
  return 220-forced+sum(incident.slice(0,slack));
}

function matchingBounds(n, maxEdges) {
  const result=Array(maxEdges+1).fill(0);
  const degrees=[];
  function finish(totalDegree) {
    if(totalDegree % 2) return;
    const m=totalDegree/2, adjacentPairs=sum(degrees.map(choose2)), delta=degrees[n-1];
    const disjointPairs=choose2(m)-adjacentPairs;
    let twiceCross=0, squares=0, trianglePairs=0;
    for(let v=0;v<n;v++) {
      const degree=degrees[v], other=degrees.filter((_,i)=>v!==i).reverse().slice(0,degree);
      const otherStubs=sum(other.map(x=>Math.max(0,x-1)));
      twiceCross+=Math.max(0,degree-1)*otherStubs;
      squares+=degree*(degree-1)**2;
      const triangles=Math.min(choose2(degree),Math.floor(otherStubs/2));
      trianglePairs+=Math.max(0,degree-2)*triangles;
    }
    const induced=Math.max(0,Math.ceil(disjointPairs-Math.min(squares,twiceCross)/2));
    const good=Math.max(0,disjointPairs-trianglePairs);
    const missing=delta ? Math.max(Math.ceil(induced/delta), Math.ceil(good/Math.max(delta,2*delta-2))) : 0;
    result[m]=Math.max(result[m],m*(n-2)-adjacentPairs-missing);
  }
  function extend(totalDegree,last) {
    if(degrees.length===n) { finish(totalDegree); return; }
    const remaining=n-degrees.length;
    for(let i=last;i<n && totalDegree+remaining*i<=2*maxEdges;i++) {
      degrees.push(i); extend(totalDegree+i,i); degrees.pop();
    }
  }
  extend(0,0);
  return result;
}

function minorityBound(n,maximum,matched) {
  let bound=0;
  for(let m=0;m<=maximum;m++) {
    const lo=Math.floor(2*m/n), extra=2*m-n*lo;
    const adjacentPairs=n*choose2(lo)+extra*lo;
    bound=Math.max(bound,m*(n-2)-adjacentPairs);
  }
  if(matched && maximum<matched.length) bound=Math.min(bound,Math.max(...matched.slice(0,maximum+1)));
  return bound;
}

function restrictionCertificate(data,slack,d,matched) {
  for(let mask=0;mask<4096;mask++) {
    const n=bits(mask);
    if(n<10) continue;
    const lower=n===12 ? d : n===11 ? Math.ceil((36*d-2310)/28) : Math.ceil((36*d-3780)/21);
    for(let colour=0;colour<2;colour++) {
      const costs=data.pairs.filter(p=>(p.mask&mask)===p.mask).map(p=>p.losses[colour]).sort((a,b)=>a-b);
      let count=0, left=slack;
      while(count<costs.length && costs[count]<=left) { left-=costs[count]; count++; }
      const upper=minorityBound(n,count,matched[n]);
      if(upper<lower) return {mask,n,colour,maximum_pairs:count,upper,lower};
    }
  }
  return null;
}

function verify() {
  const matched={11:matchingBounds(11,14),12:matchingBounds(12,18)};
  if(Math.max(...matched[11].slice(0,13))!==84 || Math.max(...matched[12])!==132) throw Error("matching bounds");
  const ledger={};
  for(const d of [133,134]) {
    const profiles=listProfiles(d);
    let capacityPass=0, trianglePass=0, restrictedPass=0;
    const residual=[];
    for(const profile of profiles.result) {
      const data=pairData(profile.vertices), need=172-d, slack=data.capacity-2*need;
      if(slack<0 || Math.min(data.limitU,data.limitV)<need) continue;
      capacityPass++;
      if(forcedTripleBound(data,slack)<d) continue;
      trianglePass++;
      const restriction=restrictionCertificate(data,slack,d,matched);
      if(restriction) { residual.push({counts:profile.counts,marks:profile.marks,restriction}); continue; }
      restrictedPass++;
      const counts=profile.counts,marks=profile.marks;
      if(d!==133 || slack!==14 || counts[0]!==1 || counts[5]!==5 || counts[7]!==5 || counts[8]!==1 ||
          marks[0]!==0 || marks[8]!==0) throw Error("uncovered residual");
      residual.push({counts,marks,restrict:"red/red vertex",slack});
    }
    const tally=[profiles.considered,capacityPass,trianglePass,restrictedPass];
    const expected=d===133?[868,368,14,2]:[332,133,2,0];
    if(tally.some((x,i)=>x!==expected[i])) throw Error("degree/profile ledger "+JSON.stringify(tally));
    ledger[d]={tally,residual};
  }
  return {matched,ledger};
}

const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const output=verify();
assert.deepEqual(output,JSON.parse(fs.readFileSync(path.join(__dirname,'receipt.json'),'utf8')));
console.log(JSON.stringify(output.ledger ? Object.values(output.ledger).map(r=>r.tally) : Object.values(output.results).map(r=>[r.full,r.capacity,r.after_triangle.length,r.after_minority.length])));
