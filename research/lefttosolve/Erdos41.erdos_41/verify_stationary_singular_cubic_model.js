// Node 18+. Tests the deterministic part of StationarySingularCubicMeasure.md.
// Fourier decay is supplied by Shmerkin's theorem and is not a numerical claim.
"use strict";
function insist(test,name){if(!test)throw Error(name);}
function random(seed){
  let state=seed>>>0;
  return n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*n);};
}
function sampleShell(Q,depth,n,seed){
  const next=random(seed), choices=new Map(), rows=new Map();
  const unit=BigInt(Q)**BigInt(depth);
  while(rows.size<n){
    const digits=[];let x=0n;
    for(let i=0;i<depth;++i){
      const key=digits.join("/");
      if(!choices.has(key))choices.set(key,next(8));
      const digit=choices.get(key)+8*next(Q/8);
      x=BigInt(Q)*x+BigInt(digit);digits.push(digit);
    }
    rows.set(x.toString(),{digits,x,site:3n*unit+x});
  }
  const sites=[...rows.values()];
  let gaps=0;
  for(let i=0;i<n;++i)for(let j=0;j<i;++j){
    const cut=sites[i].digits.findIndex((d,t)=>d!==sites[j].digits[t]);
    const quantum=BigInt(Q)**BigInt(depth-cut-1);
    const diff=abs(sites[i].x-sites[j].x);
    insist(diff>=7n*quantum&&diff<=(BigInt(Q)-7n)*quantum,"first disagreement");
    ++gaps;
  }
  return {sites:sites.map(s=>s.site),unit,gaps};
}
function abs(x){return x<0n?-x:x;}
function audit(Q,depth,n,count,seed){
  const {sites,unit,gaps}=sampleShell(Q,depth,n,seed);
  const full=[];
  for(let j=0;j<count;++j){
    const R=BigInt(Q)**BigInt(j);
    for(const x of sites)full.push({x:x*R,scale:unit*R});
  }
  let triples=0, signed=0, equalityCases=0;
  for(let i=0;i<full.length;++i)for(let j=0;j<=i;++j)for(let k=0;k<=j;++k){
    const A=full[i], B=full[j], C=full[k], lo=2n*C.scale, hi=12n*A.scale;
    for(const t of [A.x+B.x+C.x,A.x+B.x-C.x,A.x-B.x+C.x,-A.x+B.x+C.x]){
      const value=abs(t);
      insist(value>=lo&&value<=hi,"signed support separation");
      if(value===lo)++equalityCases;
      ++signed;
    }
    ++triples;
  }
  return {Q,depth,shellSites:n,numberOfScales:count,nativeGaps:gaps,unorderedTriples:triples,
    testedSignsUpToReflection:signed,attainedLowerBound:equalityCases};
}
function accounting(){
  const Q=4096, p=17/48, eps=p-1/3, z=Q**(-eps);
  insist(3*p>1&&2*p<1&&2*p<0.75,"integrability range");
  let checked=0;
  for(let d=0;d<=70;++d)for(let logt=-30;logt<=30;logt+=0.125){
    let eligible=0;
    for(let logR=-35;logR<=105;++logR)
      if(logR>=logt-Math.log(12)/Math.log(Q)&&logR<=logt+d-Math.log(2)/Math.log(Q))++eligible;
    insist(eligible<=d+2,"number of active absolute scales");++checked;
  }
  let sum=0;
  for(let d=0;d<=220;++d)for(let e=0;e<=d;++e)sum+=(d+2)*z**(d+e);
  const closed=((2-z)/(1-z)**2-z*(2-z*z)/(1-z*z)**2)/(1-z);
  insist(Math.abs(sum-closed)<1e-8,"geometric accounting");
  return {realFrequencyDecayExponent:p,gapExponent:eps,scaleWindowsChecked:checked,
    summabilityFactor:Number(closed.toFixed(9))};
}
function run(){
  return {shells:[audit(4096,4,24,5,19),audit(64,5,21,5,991),audit(256,4,18,6,751)],
    scaleAccounting:accounting()};
}
console.log(JSON.stringify(run(),null,2));