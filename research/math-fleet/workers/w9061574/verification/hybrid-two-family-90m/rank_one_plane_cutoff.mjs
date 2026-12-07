import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const cert=JSON.parse(readFileSync(new URL("rank-one-plane-cutoff.json",import.meta.url),"utf8"));
  const results=rankOneSegment(cert.cutoff,cert.coordinates,cert.scale_bits,[5000000]);
  assert.deepEqual(results,cert.checkpoints);
  const small=checkSmallOrders(cert.cutoff,cert.order_cutoff);
  assert.equal(small.first,null);
  assert.deepEqual(small.exceptional,cert.large_primitive_products);
  const units=1n<<BigInt(cert.scale_bits), best=BigInt(results.at(-1).best);
  assert(best<units);
  const n=((units-best)*BigInt(cert.order_cutoff+1)+units-1n)/units;
  assert.equal(Number(n),cert.minimum_large_primes);
  const product=BigInt(cert.cutoff)**n, ht=BigInt(cert.minimum_coefficient_height);
  assert(6n**(ht-1n)<product && 6n**ht>=product);
  console.log("All projective directions have mass at most",String(best)+"/"+String(units));
  console.log("Each single-form cover needs at least",String(n),"primes above",cert.cutoff,"and height at least",String(ht));
  console.log("For two unimodular forms the uncovered pure fraction is at least",results.at(-1).transverse);
}

export function rankOneSegment(cut, coordinates, shift=40, checkpoints=[], tailFrom=null) {
  function transverseGap(data,dimensions,scale){
  let best=Float64Array.from(data),lo=1;
  for(const {r,Q,full}of dimensions){
    const hi=data.length/(lo*full),next=new Float64Array(data.length);
    for(let k=0;k<hi;k++)for(let j=0;j<lo;j++){
      const offset=j+lo*k*full;
      let bestValue=-1,second=-1,bestClass=-1;
      const each=new Float64Array(r+1);
      for(let c=0;c<full;c++){
        const cl=c<Q?c%r:r;
        each[cl]=Math.max(each[cl],best[offset+c*lo]);
      }
      for(let cl=0;cl<=r;cl++){
        if(each[cl]>bestValue){second=bestValue;bestValue=each[cl];bestClass=cl;}
        else if(each[cl]>second)second=each[cl];
      }
      for(let c=0;c<full;c++)next[offset+c*lo]=(c<Q?c%r:r)===bestClass?second:bestValue;
    }
    best=next;lo*=full;
  }
  let gap=BigInt(scale)**2n,at=0;
  for(let i=0;i<data.length;i++){
    const v=BigInt(scale-data[i])*BigInt(scale-best[i]);
    if(v<gap){gap=v;at=i;}
  }
  return{gap_numerator:String(gap),denominator:String(BigInt(scale)**2n),first:data[at],second:best[at],at};
}
  const scale=2**shift;
  if(!Number.isSafeInteger(cut*cut) || !Number.isSafeInteger(scale+cut))throw Error("unsafe integer range");
  function pow(a,e,p){
    let z=1;
    for(;e;e=Math.floor(e/2)){if(e%2)z=z*a%p;a=a*a%p;}
    return z;
  }
  function log(x,y,n,p){
    let v=1;
    for(let j=0;j<n;j++){if(v===y)return j;v=v*x%p;}
    throw Error("missing projected logarithm");
  }
  const dimensions=coordinates.map(([r,Q])=>{
    const offsets={1:0};let buckets=1;
    for(let h=r;h<=Q;h*=r){offsets[h]=buckets;buckets+=h+h/r;}
    return {r,Q,buckets,offsets,full:Q+Q/r};
  });
  let totalBuckets=1;
  for(const t of dimensions){t.stride=totalBuckets;totalBuckets*=t.buckets;}
  const bins=new Float64Array(totalBuckets);
  const tailBins=tailFrom===null ? null : new Float64Array(totalBuckets);
  let count=0,totalUnits=0;
  function record(p,e,tau){
    count++;let key=0;
    for(const {r,Q,offsets,stride} of dimensions){
      let h=1;while(h<Q && e%(h*r)===0)h*=r;
      if(h===1)continue;
      const x=pow(2,e/h,p), y=pow(3,e/h,p);
      let d;
      if(pow(x,h/r,p)!==1)d=log(x,y,h,p);
      else{
        const j=log(y,x,h,p);
        if(j%r!==0)throw Error("nonprimitive projective logarithms");
        d=h+j/r;
      }
      key+=(offsets[h]+d)*stride;
    }
    const units=Math.floor((scale+e-1)/e);
    if(units*e<scale || (units-1)*e>=scale)throw Error("weight rounding");
    bins[key]+=units;totalUnits+=units;
    if(tailBins){const scaled=Math.floor((scale+tau-1)/tau);
      if(scaled*tau<scale || (scaled-1)*tau>=scale)throw Error("tail rounding");
      tailBins[key]+=scaled;
    }
  }
  function finish(limit){
    if(!Number.isSafeInteger(totalUnits))throw Error("inexact total");
    let data=bins,lower=1,remain=totalBuckets;
    for(const {r,Q,buckets,offsets,full} of dimensions){
      remain/=buckets;
      const next=new Float64Array(lower*full*remain);
      for(let c=0;c<full;c++){
        const levels=[0];
        for(let h=r;h<=Q;h*=r)levels.push(offsets[h]+(c<Q?c%h:h+(c-Q)%(h/r)));
        for(let j=0;j<remain;j++){
          const dst=lower*(c+j*full),src=lower*j*buckets;
          for(const level of levels){
            const start=src+lower*level;
            for(let i=0;i<lower;i++)next[dst+i]+=data[start+i];
          }
        }
      }
      lower*=full;data=next;
    }
    let best=0,at=0,pass=0;
    for(let i=0;i<data.length;i++){
      if(data[i]>best){best=data[i];at=i;}
      if(data[i]>=scale)pass++;
    }
    const tuple=[];let tmp=at;
    for(const t of dimensions){tuple.push(tmp%t.full);tmp=Math.floor(tmp/t.full);}
    return {limit,count,directions:data.length,pass,best,tuple,transverse:transverseGap(data,dimensions,scale)};
  }
  // Each segment uses odd p = 2*i+1. Factor p-1 for the surviving primes.
  const small=[];
  for(let n=2;n*n<=cut;n++)if(!small.some(q=>q*q<=n && n%q===0))small.push(n);
  const width=50000;
  const boundaries=[...new Set([...checkpoints,cut])].sort((a,b)=>a-b);
  let from=2;const out=[];
  for(const boundary of boundaries){
    const stop=Math.floor((boundary-1)/2);
    for(let lo=from;lo<=stop;lo+=width){
      const hi=Math.min(stop,lo+width-1),len=hi-lo+1,top=2*hi+1;
      const composite=new Uint8Array(len), e=new Uint32Array(len), rem=new Uint32Array(len), radical=new Uint32Array(len).fill(1), phiRad=new Uint32Array(len).fill(1);
      for(const r of small){
        if(r*r>top)break;
        if(r===2)continue;
        const residue=(r-1)/2,start=lo+((residue-lo)%r+r)%r;
        for(let i=Math.max(start,(r*r-1)/2);i<=hi;i+=r)composite[i-lo]=1;
      }
      for(let j=0;j<len;j++)if(!composite[j]){e[j]=2*(lo+j);rem[j]=e[j];}
      for(const r of small){
        if(r*r>top)break;
        const step=r===2?1:r,first=r===2?lo:lo+(r-lo%r)%r;
        for(let i=first;i<=hi;i+=step){
          const j=i-lo;
          if(composite[j])continue;
          const p=2*i+1;
          while(rem[j]%r===0)rem[j]/=r;
          while(e[j]%r===0 && pow(2,e[j]/r,p)===1 && pow(3,e[j]/r,p)===1)e[j]/=r;
          if(tailBins && r>=tailFrom && e[j]%r===0){radical[j]*=r;phiRad[j]*=r-1;}
        }
      }
      for(let j=0;j<len;j++)if(!composite[j]){
        const p=2*(lo+j)+1,r=rem[j];
        if(r>1)while(e[j]%r===0 && pow(2,e[j]/r,p)===1 && pow(3,e[j]/r,p)===1)e[j]/=r;
        if(tailBins && r>=tailFrom && e[j]%r===0){radical[j]*=r;phiRad[j]*=r-1;}
        record(p,e[j],e[j]/radical[j]*phiRad[j]);
      }
    }
    if(!tailBins)out.push(finish(boundary));
    from=stop+1;
  }
  return tailBins ? {bins,tailBins,dimensions,count,totalUnits,scale} : out;
}

function checkSmallOrders(bound,last){
  function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
  const primitive=Array(last+1).fill(1n);
  const divs=Array.from({length:last+1},()=>[]);
  for(let i=1;i<=last;i++)for(let n=2*i;n<=last;n+=i)divs[n].push(i);
  let two=1n,three=1n;
  const exceptional=[];
  for(let n=1;n<=last;n++){
    two*=2n;three*=3n;
    let z=gcd(two-1n,three-1n);
    for(const d of divs[n]){
      if(z%primitive[d]!==0n)throw Error("nonintegral primitive term");
      z/=primitive[d];
    }
    primitive[n]=z;
    // Factors dividing n can arise from lifting valuations of smaller-order primes.
    for(let r=2;r*r<=n;r++)if(n%r===0){
      for(const t of [r,n/r])while(z%BigInt(t)===0n)z/=BigInt(t);
    }
    if(n>1)while(z%BigInt(n)===0n)z/=BigInt(n);
    if(z<=BigInt(bound))continue;
    const start=String(z);
    // Every surviving prime divisor has exact order n; in particular it is 1 mod n.
    for(let a=n+1;a<=bound && BigInt(a)*BigInt(a)<=z;a+=n){
      const A=BigInt(a);
      while(z%A===0n)z/=A;
    }
    if(z>BigInt(bound))return {first:n,unaccounted:String(z),exceptional};
    exceptional.push([n,start,String(z)]);
  }
  return {first:null,exceptional};
}
