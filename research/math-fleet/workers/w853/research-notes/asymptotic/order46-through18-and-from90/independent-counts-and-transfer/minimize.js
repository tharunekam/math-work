'use strict';
function minimizes(n,limit,planes,weights,prefix=[],witnessAt=null){
 const m=n-1,r=Math.min(m-1,Math.floor((Math.sqrt(1+4*limit)-1)/2)),w=2*r+1,top=2**(w-1),all=2**w-1,stride=limit+1;
 if(!Number.isSafeInteger(limit)||limit<0||r>12||m<1||weights.length!==planes.length||!weights.length||!weights.some(x=>x>0)||weights.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('unsupported parameters');
 if(prefix.length>m||new Set(prefix).size!==prefix.length||prefix.some(v=>!Number.isSafeInteger(v)||v<1||v>m))throw Error('prefix');
 for(const p of planes)if(!Number.isSafeInteger(p.base)||p.cost.length!==n||p.cost.some(row=>row.length!==n||row.some(v=>!Number.isSafeInteger(v))))throw Error('plane shape or unit');
 const base=planes.reduce((a,p,k)=>a+BigInt(weights[k])*BigInt(p.base),0n),C=Array.from({length:n},()=>Array(n).fill(0));let ceiling=base<0n?-base:base;
 for(let i=1;i<=m;i++){let row=0n;for(let j=Math.max(1,i-r);j<=Math.min(m,i+r);j++){if(i===j)continue;const v=planes.reduce((a,p,k)=>a+BigInt(weights[k])*BigInt(p.cost[i][j]),0n),a=v<0n?-v:v;if(a>row)row=a;C[i][j]=Number(v);}ceiling+=row;}
 if(ceiling>BigInt(Number.MAX_SAFE_INTEGER))throw Error('nonexact additive representation');let start=0;for(let k=0;k<w;k++)if(1-r+k<1||1-r+k>m)start+=2**k;
 let current=new Map([[start*stride,Number(base)]]),peak=1;const trace=witnessAt===null?null:[null];if(trace&&(!Number.isInteger(witnessAt)||witnessAt<0||witnessAt>limit))throw Error('witness energy');
 for(let i=1;i<=m;i++){const next=new Map(),lower=new Map(),parents=trace?new Map():null;
  function rest(mask){let v=lower.get(mask);if(v!==undefined)return v;v=0;let row=i+1;for(let k=0;k<w;k++){if(mask&(1<<k))continue;v+=(i+1-r+k-row)**2;row++;}lower.set(mask,v);return v;}
  for(const [key,price]of current){const used=Math.floor(key/stride),energy=key-used*stride;for(let d=-r;d<=r;d++){const j=i+d,bit=1<<(r+d);if(j<1||j>m||used&bit||i<=prefix.length&&prefix[i-1]!==j)continue;const e=energy+d*d;if(e>limit)continue;
    const taken=used|bit;if(!(taken&1))continue;const mask=(taken>>1)|(i+r+1>m?top:0);if(e+rest(mask)>limit)continue;const kk=mask*stride+e,score=price+C[i][j],prior=next.get(kk);if(prior===undefined||score<prior){next.set(kk,score);if(parents)parents.set(kk,d);}}
  }if(parents)trace.push(parents);current=next;peak=Math.max(peak,next.size);
 }const total=weights.reduce((a,x)=>a+BigInt(x),0n),v=Array.from({length:stride},(_,e)=>current.get(all*stride+e)??null);let witness=null;if(trace&&v[witnessAt]!==null){let mask=all,e=witnessAt;witness=Array(n).fill(0);for(let i=m;i>=1;i--){const d=trace[i].get(mask*stride+e);if(d===undefined)throw Error('trace entry');witness[i]=i+d;mask=((((mask&~top)<<1)|1)&~(1<<(d+r)));e-=d*d;}if(e!==0||mask!==start||new Set(witness).size!==n||witness.reduce((s,j,i)=>s+(j-i)**2,0)!==witnessAt||witness.reduce((s,j,i)=>s+C[i][j],Number(base))!==v[witnessAt])throw Error('witness recovery');}return {n,limit,prefix,weights,witness,ceiling:String(ceiling),peak,minima:v,strict:v.map((x,L)=>x===null?null:256n*BigInt(n*n)*BigInt(x)>BigInt(L)*1000000000n*total)};
}
module.exports={minimizes};