"use strict";
function prime(p) { if (p<2) return false; for(let d=2;d*d<=p;d++) if(p%d===0) return false; return true; }
function mod(x,p) { const a=x%p; return a<0 ? a+p:a; }
function chebyshev(x,n,p) {
  let f=1,df=0,ddf=0,g=mod(x+1,p),dg=1,ddg=0;
  if(n===0)return [f,df,ddf];
  for(let j=1;j<n;j++){
    const h=mod(x*g-f,p),dh=mod(g+x*dg-df,p),ddh=mod(2*dg+x*ddg-ddf,p);
    [f,df,ddf,g,dg,ddg]=[g,dg,ddg,h,dh,ddh];
  }
  return [g,dg,ddg];
}
function main(maxPrime) {
  let fields=0, orders=0, affinePairs=0, residues=0, largestHits=0;
  const spectrum={};
  for(let p=11;p<=maxPrime;p++) if(prime(p)){
    fields++;
    for(let q=7;2*q<=p+1;q++) if(prime(q)&&((p-1)%q===0||(p+1)%q===0)){
      const n=(q-1)/2, interior=[];
      for(let x=0;x<p;x++){
        const [f,df,ddf]=chebyshev(x,n,p);
        if(mod((4-x*x)*ddf-(2*x+2)*df+n*(n+1)*f,p)!==0) throw new Error("ODE");
        if(f===0){ if(df===0||x===2||x===p-2)throw new Error("interior multiplicity"); interior.push(x); }
      }
      if(interior.length!==n) throw new Error("order");
      const set=new Set(interior), cap=Math.floor((4*q+8)/3);
      let maximum=0, degreeMaximum=0;
      for(let slope=2;slope<p-1;slope++){
        const common=new Uint16Array(p);
        for(const x of interior)for(const y of interior) common[mod(x-slope*y,p)]++;
        const hits=new Uint16Array(p);
        const all=[2,...interior];
        for(const x of all)for(const y of all)hits[mod(x-slope*y,p)]+=(x===2?1:2)*(y===2?1:2);
        for(let c=0;c<p;c++){
          const right=mod(c+2*slope,p);
          const leftInside=interior.some(y=>mod(c+slope*y,p)===2);
          const cross=Number(set.has(right))+Number(leftInside);
          const boundary=Number(right===2);
          if(cross*boundary!==0||hits[c]!==4*common[c]+2*cross+boundary)throw new Error("multiplicities");
          if(3*common[c]+cross>q+1 || hits[c]>cap) throw new Error("inequality");
          maximum=Math.max(maximum,hits[c]);degreeMaximum=Math.max(degreeMaximum,3*common[c]+cross);
          affinePairs++;
        }
      }
      const old=spectrum[q]??{fieldCount:0,maxHits:0,maxTripleCommonPlusCross:0,uniformCap:cap};
      old.fieldCount++;old.maxHits=Math.max(old.maxHits,maximum);
      old.maxTripleCommonPlusCross=Math.max(old.maxTripleCommonPlusCross,degreeMaximum);
      spectrum[q]=old;orders++;residues+=p;largestHits=Math.max(largestHits,maximum);
    }
  }
  return {characteristicBound:maxPrime,primeFields:fields,primeFieldOrderPairs:orders,
    ordinaryDifferentialEquationTests:residues,affineSlopeAndOffsetPairs:affinePairs,largestHits,spectrum};
}
if (typeof module!=="undefined" && require.main===module) process.stdout.write(JSON.stringify(main(307),null,2)+"\n");
