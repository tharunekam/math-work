"use strict";
// Node 18+. Exhaust all finite masks through 18 cells, certify the sharp
// Schur constant, and independently replay the weighted multi-scale packing.
function demand(p,m){if(!p)throw Error(m);}
function schur(){
  let masks=0,positive=0,equalityCases=0,sharpMasks=0,targets=0;
  for(let r=1;r<=9;++r){
    const n=2*r, minima=Array(r+1).fill(Infinity);
    for(let mask=0;mask<2**n;++mask){
      ++masks;const S=[];
      for(let k=1;k<=n;++k)if(mask&2**(k-1))S.push(k);
      const e=S.length-r;if(e<=0)continue;++positive;let total=0;
      for(const c of S)if(c>r){
        let count=0;for(const a of S)if(a<c&&(mask&2**(c-a-1)))++count;
        total+=count;++targets;
      }
      const min=e*(3*e-1)/2;demand(total>=min,"sharp terminal-half Schur bound");
      minima[e]=Math.min(total,minima[e]);
      if(total===min)++equalityCases;
      const split=S.every(v=>v<=r||v>2*r-e);
      if(split){demand(total===min,"sharp two-interval model");++sharpMasks;}
    }
    for(let e=1;e<=r;++e)demand(minima[e]===e*(3*e-1)/2,"actual minimum");
  }
  return {masks,aboveHalfMasks:positive,terminalTargetCounts:targets,equalityCases,explicitSharpMasks:sharpMasks};
}
function trueB3(A){const seen=new Set();for(let i=0;i<A.length;++i)for(let j=i;j<A.length;++j)for(let k=j;k<A.length;++k){
  const s=A[i]+A[j]+A[k];if(seen.has(s))return false;seen.add(s);
}return true;}
function pack(A,z,T){
  const cells=new Map();for(const x of A){const i=Math.floor((x-z)/T);if(i>0)cells.set(i,1+(cells.get(i)||0));}
  const max=Math.max(1,...cells.keys());let total=0,layerEnergy=0,recover=0,maxWeight=0;
  for(let m=2;m/2<max;m*=2){
    const v=i=>cells.get(i)||0;
    for(let c=m/2+1;c<=m;++c)for(let a=1;a<c;++a){const b=c-a;total+=v(a)*v(b)*v(c);recover+=Math.min(v(a),v(b),v(c))**3;}
    const top=Math.max(0,...Array.from({length:m},(_,i)=>v(i+1)));maxWeight=Math.max(maxWeight,top);
    for(let t=1;t<=top;++t){
      const h=Array.from({length:m},(_,i)=>v(i+1)>=t).filter(Boolean).length;
      const e=Math.max(0,h-m/2);layerEnergy+=(t**3-(t-1)**3)*e*(3*e-1)/2;
    }
  }
  const out=new Map();let direct=0;
  for(const a of A)for(const b of A)for(const c of A){
    const u=Math.floor((a-z)/T),v=Math.floor((b-z)/T),w=Math.floor((c-z)/T);
    if(u<1||v<1||u+v!==w)continue;
    const s=a+b-c;demand(a!==c&&b!==c&&s>=z-T+1&&s<=z+2*T-2,"original proper signed localization");
    out.set(s,1+(out.get(s)||0));++direct;
  }
  demand([...out.values()].every(k=>k<=2),"proper multiplicity");
  demand(layerEnergy<=recover&&recover<=total&&total===direct&&total<=6*T-4,"exact integrated Schur packing");
  return {direct,layerEnergy,maxWeight};
}
function parents(){
  const rows=[];for(let mask=0;mask<1024;++mask){
    const A=Array.from({length:10},(_,i)=>i+1).filter((_,i)=>mask&2**i);if(trueB3(A))rows.push(A);
  }
  // Add one macroscopic lacunary true row to exercise nonadjacent cells.
  const geom=[1,4,16,64,256];demand(trueB3(geom),"geometric model");rows.push(geom);
  let windows=0,siteTriples=0,totalIntegrated=0,weightedWindows=0;
  for(const A of rows)for(const T of [1,2,3,5,8,16])for(const z of [-19,-3,0,1,5]){
    const r=pack(A,z,T);++windows;siteTriples+=r.direct;totalIntegrated+=r.layerEnergy;
    if(r.maxWeight>=2)++weightedWindows;
  }
  return {trueParents:rows.length,translatedWidthTests:windows,properOrderedSiteTriples:siteTriples,weightedWindows,aggregateIntegerLowerBound:totalIntegrated};
}
function run(){return {sharpMaskCounts:schur(),sitePacking:parents()};}
console.log(JSON.stringify(run(),null,2));
