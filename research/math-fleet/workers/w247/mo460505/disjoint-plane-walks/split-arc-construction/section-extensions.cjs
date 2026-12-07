'use strict';
const assert = require('node:assert/strict');
const catalogue = require('./prime-factorizations/thirteen.json');

function localPairTest(lines,factors,infinity){
 const colors=Array.from({length:14},()=>new Array(14).fill(-1)), label=[];
 for(let k=0;k<13;k++){const match=factors[k],bye=match.find(([a,b])=>a===infinity||b===infinity);label[k]=bye[0]===infinity?bye[1]:bye[0];}
 for(let k=0;k<13;k++)for(const [a,b] of factors[k])if(a!==infinity&&b!==infinity){const x=label.indexOf(a),y=label.indexOf(b);colors[x][y]=colors[y][x]=k;}
 const lineSet=new Set(lines.map(v=>v.reduce((m,x)=>m|1<<x,0))),counts=new Int32Array(8192), matched=new Set();
 for(let mask=0;mask<8192;mask++){const a=[...Array(13).keys()].filter(x=>mask>>x&1);if(a.length!==6)continue;
  function place(rest,targets){if(!rest.length){if(lineSet.has(mask^targets))counts[mask]++;return;}
   for(let j=1;j<rest.length;j++){const c=colors[rest[0]][rest[j]],b=1<<c;if((mask&b)&&!(targets&b))place(rest.filter((_,k)=>k!==0&&k!==j),targets|b);}}
  place(a,0);if(counts[mask])matched.add(mask);
 }
 let pairs=0,withFill=0,centers=new Int32Array(13);for(const m of matched)for(let k=0;k<13;k++)if(!(m>>k&1)){let c=8191^m^(1<<k);if(m<c&&counts[c]){pairs++;withFill+=counts[m]*counts[c];centers[k]++;}}
 return {eligibleSides:matched.size,pairedSplits:pairs,orderedFillingsUpToExchange:withFill,centers:[...centers]};
}

function fiberProfiles(h) {
 const out = [];
 function extend(left, available, previous, a) {
  if (!available) { if (!left) out.push(a); return; }
  for (let x=0; x<=Math.min(left,previous); x++)
   extend(left-x,available-1,x,a.concat(x));
 }
 extend(h,7,h,[]);
 return out.map(a=>({a,p:a.reduce((s,v)=>s+v*(v-1)/2,0)}));
}
const p12=fiberProfiles(12),p13=fiberProfiles(13),p14=fiberProfiles(14);
assert.deepEqual(p12.filter(q=>q.p===5).map(q=>q.a),[[2,2,2,2,2,1,1]]);
assert.deepEqual(p12.filter(q=>q.p===6).map(q=>q.a),[[2,2,2,2,2,2,0],[3,2,2,2,1,1,1]]);
assert.deepEqual(p13.filter(q=>q.p<=6).map(q=>q.a),[[2,2,2,2,2,2,1]]);
assert.deepEqual(p14.filter(q=>q.p<=7).map(q=>q.a),[[2,2,2,2,2,2,2]]);
const triples=[];
for(let c=0;c<13;c++)for(let b=0;b<c;b++)for(let a=0;a<b;a++)triples.push([a,b,c]);
const expected=[[0,13,702,936,630,633],[1,39,650,767,692,872],[2,13,637,637,629,607],[3,13,637,715,664,784],[4,13,741,910,675,830],[7,13,676,728,647,695],[9,13,611,585,595,530],[11,13,650,715,676,811],[13,13,598,767,641,673],[14,13,676,819,687,827],[15,13,637,676,657,753],[28,39,221,0,565,551],[38,39,689,962,656,752],[132,156,546,507,676,914]];
for(const [i,entry] of catalogue.entries()) {
 const results=[13,0].map(hole=>localPairTest(triples,entry.factors,hole));
 const row=[entry.starters[0],entry.order,...results.flatMap(v=>[v.eligibleSides,v.pairedSplits])];
 assert.deepEqual(row,expected[i]); console.log(row.join(','));
}
