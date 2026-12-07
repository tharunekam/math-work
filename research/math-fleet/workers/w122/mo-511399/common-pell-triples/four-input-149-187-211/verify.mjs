import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,globalClass,span,squareRoot} from '../five-mark-1-2-53/split-descent.mjs';
import {prove} from '../../projective-grids/record-quotients/verify-rank-three-subgroup-all-heights.mjs';

import {verifySat,heightBits} from './rank-three-saturation.mjs';

function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function models(all){
 return all.origins.accepted.flatMap(m=>m.marks.map(h=>[...m.abc,h.x,h.y].join('/'))).sort();
}
function separateOriginCheck(c){
 const p=BigInt(c.p),q=BigInt(c.q),hits=[];
 for(const {z} of c.all.dest){
  const [n,d]=z.map(BigInt);
  for(let j=2n;j*q*d<n;j++){
   const b=j*(n-p*d),B=n-p*d*j,cc=j*(n-q*d),C=n-q*d*j;
   if(b%B||cc%C)continue;
   const y=squareRoot(j*(b/B)*(cc/C));if(y*y!==j*(b/B)*(cc/C))continue;
   const x=gcd(gcd(j-1n,b/B-1n),cc/C-1n);
   hits.push([(j-1n)/x,(b/B-1n)/x,(cc/C-1n)/x,x,y].join('/'));
  }
 }
 return hits.sort();
}
for(const num of [149,187,211,1199]){
 const c=JSON.parse(readFileSync(new URL('./class-'+num+'.json',import.meta.url),'utf8'));
 const roots=c.field.roots.map(BigInt),labels=[-1n,...c.primes.map(BigInt)];
 assert.equal(selmer(c).rankBound,3);
 const classes=[0n,roots[1],...c.field.gs.map(g=>BigInt(g[0]))].map(n=>globalClass(n,1n,roots,labels));
 assert.equal(span(classes).size,32);
 assert.deepEqual(heightBits(c),c.bits);
 c.bits.forEach((b,i)=>assert(b*0.693148/512<c.upper[i]));
 const d=c.minDen;
 // Since (6/pi)^2<4, the packing bound gives the displayed integer index cap.
 assert(Math.sqrt(4*c.upper.reduce((a,b)=>a*b,1)*d**3)<c.index+1);
 const r2=[149,1199].includes(num)?6:4;
 const oddCost=num===1199?2*Math.log(3)/3:0;
 assert(0.5*Math.log(c.q)-r2*Math.log(2)/6-oddCost-Math.log(c.q/(c.q-c.p))/3>16/d);
 assert.deepEqual(verifySat(c),c.finite);
 assert.equal(c.finite.counts.map(r=>r[1]).reduce(gcd),4);
 const order=c.finite.counts.find(row=>row[0]===c.frob)[1],trace=c.frob+1-order;
 assert.equal(((trace**2-4*c.frob)%3+3)%3,2);
 for(const v of [BigInt(c.p*c.q),BigInt(c.q*(c.q-c.p))])assert(squareRoot(v)**2n!==v);
 const result=prove(c.field,2);
 assert.deepEqual(result,c.all);
 assert.deepEqual(separateOriginCheck(c),models(result));
 console.log(num,'verified',result.dest.length,'destinations',result.origins.tests,'origins',models(result).length,'marks');
}
