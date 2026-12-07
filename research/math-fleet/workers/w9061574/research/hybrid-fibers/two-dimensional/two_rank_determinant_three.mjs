import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { rankOneSegment } from "./rank_one_plane_cutoff.mjs";
const cert=JSON.parse(readFileSync(new URL("two-rank-determinant-three.json",import.meta.url),"utf8"));
let previous=null;const trace=[];
for(const stage of cert.stages){
  const raw=rankOneSegment(cert.cutoff,stage.coordinates,cert.scale_bits,[],stage.tail);
  assert.equal(raw.count,5216952);
  const result=testTernary(raw,previous);previous=result.unresolved;
  trace.push([result.tested,previous.length]);console.log(trace.at(-1));
}
assert.deepEqual(trace,cert.trace);assert.equal(previous.length,0);
console.log("Every determinant-three hybrid through the prime cutoff has an exponent gap.");
function ternaryMasks(raw, ids){
  const dims=raw.dimensions,n=dims.length,S=1<<n,ri=1;
  const cuts=[[4,3],[3,2],[5,4],[7,6],[11,10],[13,12]].slice(0,n);
  const den=cuts.reduce((s,x)=>s*x[1],1),unit=raw.scale*den;
  const mu=Array.from({length:S},(_,mask)=>{
    const w=cuts.reduce((s,[a,b],j)=>(mask>>j&1)?s*a/b:s,den);
    assert(Number.isSafeInteger(w));return w;
  });
  // A raw bucket fixes h=gcd(e,Q) and the row direction at every projected prime.
  const entry=dims.map(({r,Q,full,stride,offsets},j)=>Array.from({length:full},(_,c)=>{
    const choices=[[0,0]];
    for(let h=r;h<=Q;h*=r){
      const d=c<Q?c%h:h+(c-Q)%(h/r);
      choices.push([(offsets[h]+d)*stride,(1<<j)|(j===ri&&h>=9?S:0)]);
    }
    return choices;
  }));
  const words=Math.ceil((2*S)/32),size=dims.reduce((s,x)=>s*x.full,1);
  const weak=new Uint32Array(size*words),strong=new Uint32Array(size*words);
  for(const id of new Set(ids)){
    let index=id;
    const choices=dims.map((x,j)=>{const c=index%x.full;index=Math.floor(index/x.full);return entry[j][c];});
    const normal=new Float64Array(2*S),tails=new Float64Array(2*S);
    function collect(j,key,support){
      if(j===n){normal[support]+=raw.bins[key];tails[support]+=raw.tailBins[key];return;}
      for(const [offset,flag]of choices[j])collect(j+1,key+offset,support|flag);
    }
    collect(0,0,0);
    for(let mask=0;mask<S;mask++)for(let tail=0;tail<2;tail++){
      const code=2*mask+tail,ws=tail?tails:normal,ss=tail?normal:tails;
      let w=0,s=0;
      for(let bits=0;bits<2*S;bits++){
        // A weak scalar's mod-3 exception cuts one ternary subdigit after its residue is fixed.
        const weakMask=(bits&S)?mask:mask&~(1<<ri);
        w+=ws[bits]*mu[bits&weakMask]*((bits>>ri&1)?3:1);
        s+=ss[bits]*mu[bits&(S-1-mask)];
      }
      assert(Number.isSafeInteger(w)&&Number.isSafeInteger(s));
      if(w<unit)weak[id*words+(code>>5)]|=1<<(code%32);
      if(s<unit)strong[id*words+(code>>5)]|=1<<(code%32);
    }
  }
  function compatible(a,b){
    for(let j=0;j<words;j++)
      if((weak[a*words+j]&strong[b*words+j])||(weak[b*words+j]&strong[a*words+j]))return true;
    return false;
  }
  return {size,compatible};
}

function testTernary(raw,previous=null){
  const dims=raw.dimensions,size=dims.reduce((s,x)=>s*x.full,1);
  let tested=0;const unresolved=[];
  if(previous){
    const extra=dims.at(-1),base=size/extra.full,needed=new Set();
    for(const pair of previous)for(const id of pair)for(let c=0;c<extra.full;c++)needed.add(id+base*c);
    const {compatible}=ternaryMasks(raw,needed);
    for(const [i,j]of previous)for(let c=0;c<extra.full;c++)for(let d=0;d<extra.full;d++){
      if(c===d)continue;const a=i+base*c,b=j+base*d;tested++;
      if(!compatible(a,b))unresolved.push([a,b]);
    }
    return {tested,unresolved};
  }
  const {compatible}=ternaryMasks(raw,Array.from({length:size},(_,i)=>i));
  const stride=[];let lower=1;for(const x of dims){stride.push(lower);lower*=x.full;}
  const near=dims.map(({r,Q,full})=>Array.from({length:full},(_,a)=>{
    const reduction=(c,h)=>c<Q?c%h:h+(c-Q)%(h/r);
    return Array.from({length:full},(_,i)=>i).filter(b=>r===3?
      reduction(a,3)===reduction(b,3)&&reduction(a,9)!==reduction(b,9):reduction(a,r)!==reduction(b,r));
  }));
  for(let a=0;a<size;a++){
    const opts=dims.map((x,j)=>near[j][Math.floor(a/stride[j])%x.full]);
    function visit(j,b){
      if(j===dims.length){if(a<=b){tested++;if(!compatible(a,b))unresolved.push([a,b]);}return;}
      for(const c of opts[j])visit(j+1,b+c*stride[j]);
    }
    visit(0,0);
  }
  return {tested,unresolved};
}
