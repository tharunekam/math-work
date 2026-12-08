"use strict";
function audit(){
 let graphs=0,paths=0,pairs=0,triangles=0,quadrangles=0,splitGraphs=0,projectionChecks=0,positiveHall=0,pruneChecks=0,arith=0;
 function graph(rows){return rows.map(r=>[...new Set(r)])}
 function check(rows,original=null){
  rows=graph(rows);const m=rows.length,sites=new Map(),shared=Array.from({length:m},()=>new Map());
  for(let i=0;i<m;i++)for(const x of rows[i]){if(!sites.has(x))sites.set(x,[]);sites.get(x).push(i)}
  for(const [x,rs] of sites)for(const p of rs)for(const q of rs)if(p!==q){if(shared[p].has(q))throw Error("not linear");shared[p].set(q,x)}
  let L=0,P=0,T=0,Q=0,D=0;const tmap=new Map();
  for(let r=0;r<m;r++)for(const x of rows[r])for(const y of rows[r])if(x!==y)for(const p of sites.get(x))if(p!==r)for(const q of sites.get(y))if(q!==r){if(p===q)throw Error("repeat");const key=p*m+q;tmap.set(key,(tmap.get(key)||0)+1);L++}
  for(const l of tmap.values())P+=l*(l-1);
  const cycle=(seq)=>{
   const ss=seq.map((r,i)=>shared[r].get(seq[(i+1)%seq.length]));if(ss.some(x=>x===undefined)||new Set(ss).size!==seq.length)return;
   if(seq.length===3){T++;D+=4*ss.reduce((s,x)=>s+sites.get(x).length-2,0)}
   else Q++;
   if(original){const os=ss.map(x=>original.get(x));if(new Set(os).size!==seq.length)throw Error("bad projection");projectionChecks++}
  };
  for(let a=0;a<m;a++)for(const b of shared[a].keys())if(b>a)for(const c of shared[b].keys())if(c>a&&c!==b){
   if(b<c)cycle([a,b,c]);
   for(const d of shared[c].keys())if(d>a&&d!==b&&d!==c&&b<d)cycle([a,b,c,d]);
  }
  if(P!==8*Q+D)throw Error(`identity ${P} ${Q} ${D}`);
  if(m*m*(P+L)<L*L)throw Error("Cauchy");
  graphs++;paths+=L;pairs+=P;triangles+=T;quadrangles+=Q;
  return {L,P,T,Q,D,sites};
 }
 function split(rows,k){
  const orig=check(rows),out=rows.map(()=>[]),mapping=new Map();let id=0;
  for(const [x,rs] of orig.sites)for(let j=0;j<rs.length;j+=k){const v=id++;mapping.set(v,x);for(const r of rs.slice(j,j+k))out[r].push(v)}
  if(id>orig.sites.size+rows.length)throw Error("split size");
  const a=check(out,mapping);if(a.T>orig.T||a.Q>orig.Q)throw Error("count projection");if(a.D>12*k*a.T)throw Error("degenerate cap");
  splitGraphs++;
  if(orig.sites.size<=rows.length){positiveHall++;const alive=out.map(r=>new Set(r));let change=true,cut=Math.max(1,Math.floor(k/8));while(change){change=false;let counts=new Map();for(const r of alive)for(const x of r)counts.set(x,(counts.get(x)||0)+1);for(const r of alive){if(r.size&&r.size<cut){r.clear();change=true}else for(const x of [...r])if(counts.get(x)<cut){r.delete(x);change=true}}}
   const core=alive.map(r=>[...r]);const E=core.reduce((s,r)=>s+r.length,0);const cc=check(core,mapping);if(E<rows.length*k-(rows.length+id)*(cut-1))throw Error("pruning");if(cc.L<E*(cut-1)**3)throw Error("path lower");pruneChecks++;
  }
 }
 // affine planes are dense positive controls (rows > points, all pairwise linear)
 for(const p of [2,3,5,7]){let R=[];for(let a=0;a<p;a++)for(let b=0;b<p;b++)R.push(Array.from({length:p},(_,x)=>x*p+(a*x+b)%p));for(let b=0;b<p;b++)R.push(Array.from({length:p},(_,y)=>b*p+y));split(R,p)}
 // exhaustive labelled linear 3-uniform families on six sites, up to four rows.
 const triples=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++)triples.push([a,b,c]);
 function rec(R,i){if(R.length)split(R,3);if(R.length===4)return;for(let j=i;j<triples.length;j++)if(R.every(r=>r.filter(x=>triples[j].includes(x)).length<2))rec([...R,triples[j]],j+1)}
 rec([],0);
 // Signed and enormous integer phases: all row directions > k, hence linear.
 let seed=711;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 for(let t=0;t<250;t++){const k=2+rand(6),P=[11,13,17,19,23,29,31,37],base=t%5===0?10n**60n:0n;let R=P.map(p=>{let a=base+BigInt(rand(151)-75);return Array.from({length:k},(_,i)=>a+BigInt(p*i))});split(R,k);arith++}
 return {graphs,paths,pairs,triangles,quadrangles,splitGraphs,projectionChecks,positiveHall,pruneChecks,arithmeticFamilies:arith,failures:0};
}
console.log(JSON.stringify(audit(),null,2));
