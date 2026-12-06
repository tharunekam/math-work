function run() {
 const blocksList=[[[5,13],[29,37],[101,109]],[[13,17],[53,61],[181,193]],[[5,17],[41,73],[257,269]]];
 const sizes=[16,32,64,128];
 const N=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 let seed=6612701; const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
 const results=[];
 for(const blocks of blocksList) for(const n of sizes){
  const R=Math.ceil(Math.sqrt(32*n)),max=4*R*R;
  const disk=[[],[]];
  for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(x*x+y*y<=R*R)disk[(x+y)&1].push([x,y]);
  for(const p of disk)p.sort((a,b)=>N(a,[0,0])-N(b,[0,0])||a[0]-b[0]||a[1]-b[1]);
  const hit=new Uint8Array(max+1);
  for(let t=1;t<=max;t++)hit[t]=blocks.reduce((k,ps)=>k+Number(ps.some(p=>t%p===0)),0);
  const pool=disk.map(ps=>{
   const set=new Set(Array.from({length:Math.min(ps.length,4*n)},(_,i)=>i));
   while(set.size<Math.min(ps.length,Math.max(512,10*n)))set.add(rnd()%ps.length);
   return [...set].map(i=>ps[i]);
  });
  const summary=(A,B)=>{
   const h=new Map();let E=0,E3=0;
   for(const a of A)for(const b of B){const t=N(a,b);h.set(t,(h.get(t)||0)+1);E+=+(hit[t]>=2);E3+=+(hit[t]===3);}
   return {K:h.size,E,E3,gcd:[...h.keys()].reduce(gcd,0),hist:[...h].sort((a,b)=>a[0]-b[0])};
  };
  const ref=summary(pool[0].slice(0,n),pool[1].slice(0,n));
  let idx=[Array.from({length:n},(_,i)=>i),Array.from({length:n},(_,i)=>i)];
  // Coverage seed, not the final optimization objective.
  for(let round=0;round<6;round++){
   const s=round%2,o=1-s;
   idx[s]=pool[s].map((p,i)=>{let E=0;const h=new Set();for(const j of idx[o]){const t=N(p,pool[o][j]);h.add(t);E+=+(hit[t]>=2);}return {i,E,K:h.size};}).sort((a,b)=>b.E-a.E||a.K-b.K||a.i-b.i).slice(0,n).map(v=>v.i);
  }
  const seedMask=idx.map((a,s)=>a.map(i=>pool[s][i])),start=summary(...seedMask);
  const floor=Math.ceil(start.E/2);
  const optimize=(initial,floor)=>{
   let ids=initial.map(a=>a.slice()), moves=0, sweeps=0;
   let hist=new Int32Array(max+1),K=0,E=0;
   for(const i of ids[0])for(const j of ids[1]){let t=N(pool[0][i],pool[1][j]);if(hist[t]++===0)K++;E+=+(hit[t]>=2);}
   for(let round=0;round<8;round++){
    let s=round%2,o=1-s;
    // Cache exact per-candidate rows for the fixed opposite color.
    const rows=pool[s].map(p=>{
     const m=new Map();let e=0;for(const j of ids[o]){const t=N(p,pool[o][j]);m.set(t,(m.get(t)||0)+1);e+=+(hit[t]>=2);}
     return {h:[...m],e};
    });
    const used=new Set(ids[s]);let changes=0;
    // Deterministic shuffle, then exhaust all one-point replacements for each visited pin.
    const order=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){const j=rnd()%(i+1);[order[i],order[j]]=[order[j],order[i]];}
    for(const at of order){
     const old=ids[s][at],r=rows[old];used.delete(old);
     for(const [t,c] of r.h){hist[t]-=c;if(hist[t]===0)K--;} E-=r.e;
     let best=old,bk=Infinity,be=-1;
     for(let j=0;j<rows.length;j++)if(!used.has(j)){
      const z=rows[j];if(E+z.e<floor)continue;
      let k=0;for(const [t] of z.h)if(hist[t]===0)k++;
      if(k<bk||(k===bk&&(z.e>be||(z.e===be&&j<best)))){best=j;bk=k;be=z.e;}
     }
     if(!Number.isFinite(bk))throw Error("old feasible");
     for(const [t,c] of rows[best].h){if(hist[t]===0)K++;hist[t]+=c;}E+=rows[best].e;
     ids[s][at]=best;used.add(best);if(best!==old){changes++;moves++;}
    }
    sweeps++;
    const v=summary(...ids.map((a,s)=>a.map(i=>pool[s][i])));if(v.K!==K||v.E!==E||E<floor)throw Error("incremental mismatch");
    if(!changes&&round%2===1)break;
   }
   const masks=ids.map((a,s)=>a.map(i=>pool[s][i]));return {A:masks[0],B:masks[1],moves,sweeps,...summary(...masks)};
  };
  // Compare actual-palette descent under a nontrivial coverage floor, and compact-start control.
  const constrained=optimize(idx,floor);
  const compact=optimize([Array.from({length:n},(_,i)=>i),Array.from({length:n},(_,i)=>i)],0);
  if(constrained.K>start.K||compact.K>ref.K)throw Error("not monotone");
  results.push({blocks,n,R,poolSizes:pool.map(a=>a.length),floor,seed:{A:seedMask[0],B:seedMask[1],...start},ref:{K:ref.K,E:ref.E},constrained,compact});
 }
 return results;
}
function review(rows){
 let pairs=0,entries=0,checks=0;const gcd=(a,b)=>b?gcd(b,a%b):a;
 for(const row of rows){
  const {n,R,blocks}=row;
  const roots=blocks.map(ps=>ps.map(p=>{const q=BigInt(p);let r=0n;while((r*r+1n)%q)r++;return [q,r];}));
  for(const key of ["seed","constrained","compact"]){
   const {A,B,K,E,E3,hist,gcd:g}=row[key],all=new Set([...A,...B].map(p=>p.join(",")));
   if(A.length!==n||B.length!==n||all.size!==2*n||[...A,...B].some(([x,y])=>x*x+y*y>R*R))throw Error("mask");
   const h=new Map();let e=0,e3=0;
   for(const a of A)for(const b of B){
    const [x,y]=a.map(BigInt),[u,v]=b.map(BigInt);
    const t=x*x+y*y+u*u+v*v-2n*(x*u+y*v);h.set(t,(h.get(t)||0)+1);
    let hit=0;for(const ps of roots)if(ps.some(([p,r])=>(x-u+r*(y-v))%p===0n||(x-u-r*(y-v))%p===0n))hit++;
    e+=+(hit>=2);e3+=+(hit===3);pairs++;
   }
   const sorted=[...h].map(([t,c])=>[Number(t),c]).sort((a,b)=>a[0]-b[0]);
   if(JSON.stringify(sorted)!==JSON.stringify(hist)||h.size!==K||e!==E||e3!==E3||sorted.map(x=>x[0]).reduce(gcd,0)!==g)throw Error("review");
   entries+=K;checks++;
  }
 }
 return {pairs,entries,checks};
}
const rows=run(); console.log(JSON.stringify({rows,audit:review(rows)},null,2));
