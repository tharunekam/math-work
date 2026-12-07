'use strict';
const {denseCongruenceClasses}=require('./positive-direction-integral-census.cjs');
function sieve(queries,L,threshold=80){
 if(!queries.length||L%2||L>64||!Number.isInteger(threshold))throw Error('sieve parameters');
 const qmap=new Map(),table=new Map();
 for(const z of queries){if(qmap.has(z.n))throw Error('duplicate modulus');qmap.set(z.n,z);const a=new Uint8Array(1+Math.floor(z.n/2));a.fill(255);table.set(z.n,a);}
 const scan=denseCongruenceClasses(L/2,Math.min(...qmap.keys()),0,2**20,null,(n,s,a,b,c,d,len)=>{
  if(len>L)return;const t=table.get(n);let e=Math.abs((b*c-a*d)%n);e=Math.min(e,n-e);if(len<t[e])t[e]=len;
 },{translationsOnly:true,acceptLevel:n=>qmap.has(n)});
 const details=[],counts={mixed:0,diameter:0,population:0,undecided:0},next=[];
 for(const {n,ks} of queries){const t=table.get(n),out=[],left=[];
  for(const k of ks){
   if(t[k]<=L&&t[k]<=k){out.push([k,'mixed',t[k]]);counts.mixed++;continue;}
   const options=[];
   for(const D of [k+1,k+2]){
    if(t[k]<=L&&Math.min(k+2,t[k])!==D||t[k]>L&&D<Math.min(k+2,L+1))continue;
    let terminal=0,preceding=0,tail=0,neg=0,far=null;
    for(let e=0;e<t.length;e++){
     const finite=t[e]<=L,upper=e+2,lo=Math.min(upper,finite?t[e]:L+1);
     if(lo>D){far=[e,lo];break;}
     const wt=e===0||2*e===n?1:2;
     for(const delta of [0,2]){
      const a=Math.min(e+delta,finite?t[e]:L+1),b=Math.min(e+delta,finite?t[e]:Infinity);
      if(a>=D-1)tail+=wt;
      if(a===D){terminal+=wt;if(delta===2&&e)neg+=wt;}
      if(a===D-1&&b===D-1)preceding+=wt;
     }
    }
    if(far){options.push([D,'diameter',...far]);continue;}
    // At +/-k the negatives attain D; the positives attain k by the split hypothesis.
    const w=2,negLower=Math.min(k+2,t[k]<=L?t[k]:L+1);
    if(negLower<D){terminal+=w;neg+=w;if(negLower<D-1)tail+=w;}
    // The positive k-neighbours count toward preceding/tail when D=k+1.
    const posLow=Math.min(k,t[k]<=L?t[k]:L+1);
    if(k===D-1){if(posLow<D-1){preceding+=w;tail+=w;}}
    const P=preceding+4*neg,U=tail+4*neg;
    if(terminal>threshold||P>=threshold||U>=2*threshold){
     options.push([D,'population',terminal,P,U]);continue;
    }options.push([D,'undecided',terminal,P,U]);
   }
   if(!options.length)throw Error('split with no diameter');
   const tag=options.some(r=>r[1]==='undecided')?'undecided':options.every(r=>r[1]==='diameter')?'diameter':'population';
   if(tag==='undecided')left.push(k);counts[tag]++;out.push([k,tag,options]);
  }
  if(left.length)next.push({n,ks:left});details.push({n,rows:out});
 }
 const {levels,...source}=scan;return {L,threshold,source,counts,details,next};
}
module.exports={sieve};
