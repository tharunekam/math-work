import {realCyclotomic} from "./polygon-shared.mjs";

export function certifyFifteen(f) {
  const {add,sub,mul,ct,quotient}=f, sq=a=>mul(a,a);
  const old=Array.from({length:7},(_,i)=>sub([2],ct(2*i+2)));
  const traces=Array.from({length:8},(_,i)=>ct(2*i));
  const params=new Map(), ratios=new Map();
  function include(x,z,reason) {
    const b=quotient(x,z);
    if(b.p.length===0 || (b.p.length===1 && Math.abs(b.p[0])===b.d))return;
    const k=JSON.stringify(b);
    if(!params.has(k))params.set(k,{b,source:[]});
    const reasons=params.get(k).source;
    if(!reasons.includes(reason))reasons.push(reason);
  }
  let doubleTests=0,nonunitPairs=0;
  for(let i=0;i<8;i++)for(let j=0;j<i;j++)for(let a=0;a<7;a++)for(let h=0;h<7;h++){
    if(a===h)continue;
    doubleTests++;
    const x=sub(old[a],old[h]), z=sub(traces[j],traces[i]);
    if(add(sub(sq(x),mul(traces[i],mul(x,z))),mul(sub([1],old[a]),sq(z))).length)continue;
    if(sub(sq(x),sq(z)).length)nonunitPairs++;
    include(x,z,"two old spokes");
    include(z,x,"two old spokes after inverse scaling");
  }
  for(let i=0;i<7;i++)for(let j=0;j<7;j++)if(i!==j)
    ratios.set(JSON.stringify(quotient(old[i],old[j])),[old[i],old[j]]);
  let ratioTests=0;
  for(const [x,z] of ratios.values())for(const w of traces)for(const l of old) {
    ratioTests++;
    const num=sub(add(x,z),mul(l,z)), den=mul(z,w);
    if(!den.length)throw Error("zero trace at an odd polygon order");
    if(!sub(mul(sq(num),z),mul(x,sq(den))).length)
      include(num,den,"internal old chord and one old spoke");
  }

  const spectra=new Map();
  for(let mask=1;mask<32768;mask++) {
    const vertices=Array.from({length:15},(_,i)=>i).filter(i=>(mask>>i)&1);
    let offsets=0;
    for(let i=0;i<vertices.length;i++)for(let j=0;j<i;j++){
      const d=vertices[i]-vertices[j];
      offsets|=1<<(Math.min(d,15-d)-1);
    }
    if(!spectra.has(offsets)||spectra.get(offsets).length<vertices.length)
      spectra.set(offsets,vertices);
  }
  const equalities=[],caseDetails=[];
  for(const {b,source} of params.values()) {
    const z=[b.d],x=b.p,z2=sq(z),x2=sq(x),xz=mul(x,z);
    const angular=traces.map(w=>sub(add(x2,z2),mul(xz,w)));
    const results=[];
    for(const center of [false,true]) {
      const fixed=[...old.map(l=>mul(z2,l)),...angular];
      if(center)fixed.push(x2,z2);
      let maxSites=0;
      for(const [offsets,vertices] of spectra) {
        const lengths=new Set(fixed.map(l=>l.toString()));
        for(let i=0;i<7;i++)if((offsets>>i)&1)lengths.add(mul(x2,old[i]).toString());
        if(lengths.size>14)continue;
        maxSites=Math.max(maxSites,vertices.length);
        if(center && vertices.length>=4 || !center && vertices.length>=6)
          throw Error("excessive population at this radius");
        if(!center && vertices.length===5) {
          if(offsets!==(1<<2|1<<5))throw Error("non-pentagonal equality orbit");
          equalities.push({b,vertices,numberOfLengths:lengths.size});
        }
      }
      results.push({center,maxSites});
    }
    caseDetails.push({b,source,results});
  }
  if(params.size!==12||equalities.length!==2)
    throw Error("unexpected number of candidates or equality types");
  return {field:f.P,old,traces,doubleTests,nonunitPairs,nonidentityRatios:ratios.size,
          ratioTests,signedCandidates:params.size,
          checkedSubsets:32767,differentOffsetSpectra:spectra.size,
          totalSiteUpperBound:20,centerSiteUpperBound:19,equalities,caseDetails};
}

console.log(JSON.stringify(certifyFifteen(realCyclotomic(15)),null,2));
