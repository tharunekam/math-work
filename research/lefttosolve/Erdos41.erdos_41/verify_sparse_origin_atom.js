// Run with node verify_sparse_origin_atom.js. Exact integer arithmetic throughout.
"use strict";
let old=[],V=0n;
const out=[];
for(const p of [11,17,29,43]){
  const H=Math.floor(p/4),B=4*p;
  const b=Array.from({length:p},(_,t)=>B*B*t+B*((t*t)%p)+(t*t*t%p));
  const coarse=b.map(z=>Math.floor(z/H)),fine=b.map(z=>z%H);
  const oldPairs=new Set();
  for(let i=0;i<p;i++)for(let j=i;j<p;j++){const g=coarse[i]+coarse[j];if(oldPairs.has(g))throw Error("coarse Sidon failure");oldPairs.add(g);}
  const w=3n*V+3n*BigInt(H)+BigInt(p)**10n+1n, cmax=BigInt(Math.max(...coarse));
  const marker=4n*(V+w*cmax+BigInt(H)+1n);
  const block=coarse.map((z,t)=>marker+w*BigInt(z)+BigInt(fine[t]));
  const hist=new Map();function add(h,x,count){h.set(x,(h.get(x)||0n)+count);}
  for(const a of block)for(const b of block)for(const c of block)add(hist,a+b+c,1n);
  const smooth=new Map();for(const [s,v] of hist)for(let t=0;t<H;t++)add(smooth,s+BigInt(t),v);
  let mass=0n,energy=0n;for(const v of smooth.values()){mass+=v;energy+=v*v;}
  const cardinalBound=(3n*cmax+1n)*BigInt(4*H);
  if(mass!==BigInt(H)*BigInt(p)**3n||BigInt(smooth.size)>cardinalBound||energy*cardinalBound<mass*mass)throw Error("smoothing inequality");
  old=old.concat(block);V=old[old.length-1];const global=new Set();
  for(let i=0;i<old.length;i++)for(let j=i;j<old.length;j++)for(let k=j;k<old.length;k++){const s=old[i]+old[j]+old[k];if(global.has(s))throw Error("ordinary triple collision");global.add(s);}
  out.push({p,H,sites:old.length,triples:global.size,smooth_support:smooth.size,smooth_energy:energy.toString(),height:V.toString()});
}
console.log(JSON.stringify(out));
