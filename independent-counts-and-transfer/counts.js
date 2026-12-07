'use strict';
function counts(n,limit,prefix=[]){
 const m=n-1,r=Math.min(m-1,Math.floor((Math.sqrt(1+4*limit)-1)/2)),w=2*r+1,top=2**(w-1),all=2**w-1,stride=limit+1;
 if(!Number.isSafeInteger(limit)||limit<0||r>12||m<1)throw Error('unsupported bounds');
 let start=0;for(let k=0;k<w;k++)if(1-r+k<1||1-r+k>m)start+=2**k;
 let current=new Map([[start*stride,1n]]),peak=0;
 for(let i=1;i<=m;i++){const next=new Map(),lower=new Map();
  function rest(mask){let v=lower.get(mask);if(v!==undefined)return v;v=0;let row=i+1;for(let k=0;k<w;k++){if(mask&(1<<k))continue;const label=i+1-r+k;v+=(label-row)**2;row++;}lower.set(mask,v);return v;}
  for(const [key,ways]of current){const used=Math.floor(key/stride),energy=key-used*stride;
   for(let d=-r;d<=r;d++){const j=i+d,bit=1<<(r+d);if(j<1||j>m||used&bit||i<=prefix.length&&prefix[i-1]!==j)continue;
    const e=energy+d*d;if(e>limit)continue;const taken=used|bit;if(!(taken&1))continue;const mask=(taken>>1)|(i+r+1>m?top:0);if(e+rest(mask)>limit)continue;const kk=mask*stride+e;next.set(kk,(next.get(kk)||0n)+ways);}
  }current=next;peak=Math.max(peak,next.size);
 }
 return {n,limit,prefix,peak,counts:Array.from({length:stride},(_,e)=>String(current.get(all*stride+e)||0n))};
}
function brute(n,limit){const a=Array.from({length:n-1},(_,i)=>i+1),out=Array(limit+1).fill(0n);function step(i,e){if(e>limit)return;if(i===a.length){out[e]++;return;}for(let j=i;j<a.length;j++){[a[i],a[j]]=[a[j],a[i]];step(i+1,e+(a[i]-1-i)**2);[a[i],a[j]]=[a[j],a[i]];}}step(0,0);return out.map(String);}
module.exports={counts,brute};