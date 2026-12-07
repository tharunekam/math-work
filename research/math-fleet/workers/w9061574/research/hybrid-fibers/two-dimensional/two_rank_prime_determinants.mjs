import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { rankOneSegment } from "./rank_one_plane_cutoff.mjs";

const cert=JSON.parse(readFileSync(new URL("two-rank-prime-determinants.json",import.meta.url),"utf8"));
const coarse=rankOneSegment(cert.cutoff,cert.coarse,cert.scale_bits,[],11);
const refined=rankOneSegment(cert.cutoff,[...cert.coarse,cert.extra],cert.scale_bits,[],13);
for(const [key,expect] of Object.entries(cert.results)){
  const determinant=Number(key),first=inspectPairs(coarse,determinant);
  const trace=[[first.tested,first.unresolved.length]];
  let missing=first.unresolved;
  if(missing.length){
    const second=inspectPairs(refined,determinant,missing);
    trace.push([second.tested,second.unresolved.length]);missing=second.unresolved;
  }
  assert.deepEqual(trace,expect);assert.equal(missing.length,0);
  console.log("Absolute determinant",determinant,"fully excluded on coarse/refined traces",trace);
}
function feasibilityMasks(raw, determinant) {
  const dims=raw.dimensions, count=dims.length, scale=raw.scale;
  const small=[[4,3],[3,2],[5,4],[7,6],[11,10],[13,12]].slice(0,count);
  const detIndex=dims.findIndex(d=>d.r===determinant);
  if(detIndex<0)throw Error("determinant is outside the projection");
  const maskCount=1<<count, denom=small.reduce((p,x)=>p*x[1],1), unit=denom*scale;
  const largestMultiplier=small.reduce((p,x)=>p*x[0],1)*2*determinant;
  const total=raw.tailBins.reduce((a,b)=>a+b,0);
  if(!Number.isSafeInteger(total*largestMultiplier))throw Error("projected sums may exceed exact integers");
  const multipliers=Float64Array.from({length:maskCount},(_,mask)=>{
    let n=denom;
    for(let j=0;j<count;j++)if(mask>>j&1)n=n*small[j][0]/small[j][1];
    if(!Number.isSafeInteger(n))throw Error("nonintegral multiplier");
    return n;
  });
  const support=Uint8Array.from({length:raw.bins.length},(_,i)=>{
    let s=0;
    for(let j=0;j<count;j++)if(Math.floor(i/dims[j].stride)%dims[j].buckets)s|=1<<j;
    return s;
  });
  function score(mask, useTail, prescribed) {
    const base=useTail?raw.tailBins:raw.bins;
    const adjusted=prescribed && determinant===2 ? mask&~1 : mask;
    let data=Float64Array.from(base,(weight,i)=>{
      let w=weight*multipliers[support[i]&adjusted];
      if(prescribed && (support[i]>>detIndex&1))w*=determinant;
      // After prescribing parity, a quartic cut costs two only when 4 divides the period.
      if(prescribed && determinant===2 && (mask&1) &&
          i%dims[0].buckets>=dims[0].offsets[4])w*=2;
      return w;
    });
    let lo=1,hi=data.length;
    for(const {r,Q,buckets,offsets,full}of dims){
      hi/=buckets;const next=new Float64Array(lo*full*hi);
      for(let c=0;c<full;c++){
        const levels=[0];
        for(let h=r;h<=Q;h*=r)levels.push(offsets[h]+(c<Q?c%h:h+(c-Q)%(h/r)));
        for(let j=0;j<hi;j++){
          const dst=lo*(c+j*full),src=lo*j*buckets;
          for(const level of levels){
            const k=src+lo*level;
            for(let u=0;u<lo;u++)next[dst+u]+=data[k+u];
          }
        }
      }
      lo*=full;data=next;
    }
    return data;
  }
  const options=[];
  for(let mask=0;mask<maskCount;mask++){
    if(determinant!==2 && (mask>>detIndex&1))continue;
    for(const tail of [false,true])options.push([mask,tail]);
  }
  const size=dims.reduce((n,x)=>n*x.full,1),words=Math.ceil(options.length/32);
  const weak=new Uint32Array(size*words),strong=new Uint32Array(size*words);
  for(let j=0;j<options.length;j++){
    const [mask,tail]=options[j],word=j>>5,bit=1<<(j%32);
    const w=score(mask,tail,true),s=score(maskCount-1-mask,!tail,false);
    for(let i=0;i<size;i++){
      if(w[i]<unit)weak[i*words+word]|=bit;
      if(s[i]<unit)strong[i*words+word]|=bit;
    }
  }
  function compatible(a,b){
    for(let w=0;w<words;w++)
      if((weak[a*words+w]&strong[b*words+w]) || (weak[b*words+w]&strong[a*words+w]))return true;
    return false;
  }
  return {size,compatible};
}

function inspectPairs(raw,determinant,previous=null) {
  const dims=raw.dimensions,{size,compatible}=feasibilityMasks(raw,determinant);
  let tested=0;const unresolved=[];
  function inspect(a,b){tested++;if(!compatible(a,b))unresolved.push([a,b]);}
  if(previous){
    const extra=dims.at(-1),base=size/extra.full;
    if(extra.r===determinant || extra.Q!==extra.r)throw Error("unsupported refinement");
    for(const [a,b]of previous)for(let y=0;y<extra.full;y++)for(let z=0;z<extra.full;z++){
      if(y!==z)inspect(a+y*base,b+z*base);
    }
    return {tested,unresolved};
  }
  const allowed=dims.map(({r,Q,full})=>Array.from({length:full},(_,c)=>{
    const red=(x,h)=>x<Q?x%h:h+(x-Q)%(h/r);
    return Array.from({length:full},(_,b)=>b).filter(b=>r===determinant?
      red(c,r)===red(b,r) && (Q<r*r || red(c,r*r)!==red(b,r*r)):red(c,r)!==red(b,r));
  }));
  const step=[];let stride=1;for(const d of dims){step.push(stride);stride*=d.full;}
  for(let a=0;a<size;a++){
    const possible=allowed.map((v,j)=>v[Math.floor(a/step[j])%dims[j].full]);
    function visit(j,b){
      if(j===dims.length){if(a<=b)inspect(a,b);return;}
      for(const t of possible[j])visit(j+1,b+step[j]*t);
    }
    visit(0,0);
  }
  return {tested,unresolved};
}
