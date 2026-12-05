'use strict';

// Run with node single_witness_exchanges.js. Edge slots are axis-major.
function cube(n) {
  const V = 2 ** n, edges = [], id = new Map(), faces = [], cells = [];
  for (let i = 0; i < n; ++i) for (let x = 0; x < V; ++x) if (!(x & (1 << i))) {
    id.set(i * V + x, edges.length);
    edges.push([x, x ^ (1 << i), i]);
  }
  const eid = (x, i) => id.get(i * V + (x & ~(1 << i)));
  for (let i = 0; i < n; ++i) for (let j = i + 1; j < n; ++j) {
    for (let x = 0; x < V; ++x) if (!(x & ((1 << i) | (1 << j)))) {
      faces.push([eid(x,i), eid(x,j), eid(x ^ (1 << i),j), eid(x ^ (1 << j),i)]);
    }
    for (let k = j + 1; k < n; ++k) {
      const a = [i,j,k], span = (1 << i) | (1 << j) | (1 << k);
      for (let x = 0; x < V; ++x) if (!(x & span)) {
        const rims = [];
        for (let s = 0; s < 4; ++s) {
          const v = x ^ ((s & 1) << i) ^ (((s >> 1) & 1) << j), w = v ^ span;
          rims.push(edges.map(([u,y,d],e) =>
            a.includes(d) && (u & ~span) === x && ![v,w].includes(u) && ![v,w].includes(y) ? e : -1
          ).filter(e => e >= 0));
        }
        cells.push(rims);
      }
    }
  }
  return {V, edges, id:eid, faces, cells};
}
const bit = (h,e) => typeof h==='bigint' ? Number((h >> BigInt(e)) & 1n) : (h >>> e) & 1;
const change = (h,del,p,q) => typeof h==='bigint' ?
 (h & ~(1n<<BigInt(del))) | (1n<<BigInt(p)) | (1n<<BigInt(q)) :
 ((h & ~(1<<del)) | (1<<p) | (1<<q))>>>0;
const pop = h => { let s=0; if(typeof h==="bigint"){for(;h;h&=h-1n)++s;return s;} for (h>>>=0; h; h=(h & (h-1))>>>0) ++s; return s; };
function check(b,msg) { if (!b) throw Error(msg); }
function analyze(c,h,brute) {
  const E=pop(h), holes=[], donors=c.edges.map(()=>[]), mid=new Set();
  if (c.faces.some(f=>f.every(e=>bit(h,e)))) return null;
  let single=0, saturated=true;
  for (let p=0; p<c.edges.length; ++p) if (!bit(h,p)) {
    holes.push(p);
    const ds=c.faces.filter(f=>f.includes(p) && f.every(e=>e===p || bit(h,e)));
    if (!ds.length) saturated=false;
    if (ds.length===1) {
      ++single;
      for (const e of ds[0]) if(e!==p) donors[e].push(p);
    }
  }
  if(!saturated) return {saturated:false};
  const law=donors.every((hs,e)=>{
    if (hs.length<2) return true;
    const [u,v,d]=c.edges[e];
    const common=[u,v].some(x=>hs.every(q=>c.edges[q][2]!==d && c.edges[q].slice(0,2).includes(x)));
    return common && hs.every((p,i)=>hs.slice(i+1).every(q=>c.faces.some(f=>
      f.includes(p) && f.includes(q) && f.every(a=>a===p || a===q || (a!==e && bit(h,a))))));
  });
  if(brute) {
    let augmentation=false;
    const at=c.edges.map((unused,e)=>c.faces.filter(f=>f.includes(e)));
    for(let e=0;e<c.edges.length && !augmentation;++e) if(bit(h,e))
      for(let i=0;i<holes.length && !augmentation;++i) for(const q of holes.slice(i+1)) {
        const h2=change(h,e,holes[i],q);
        if(!at[holes[i]].some(f=>f.every(a=>bit(h2,a))) && !at[q].some(f=>f.every(a=>bit(h2,a)))){augmentation=true;break;}
      }
    check(law===!augmentation,'exchange equivalence');
  }
  if(!law) return {saturated:true,stable:false};
  let pairs=0;
  for(let e=0;e<donors.length;++e){
    const qs=donors[e], d=c.edges[e][2];
    if(qs.some(q=>c.edges[q][2]===d)){check(qs.length===1,'exclusive middle');mid.add(e);}
    pairs+=qs.length*(qs.length-1)/2;
  }
  check(mid.size===single,'all unique middles');
  const rims=c.cells.reduce((a,rs)=>{
    const k=rs.filter(r=>r.every(e=>bit(h,e))).length;
    check(k<=1,'two distinct rims in a three-cube');return a+k;
  },0);
  check(pairs<=2*rims && 3*single-E<=pairs,'hexagon count');
  const M=E-single;
  if(M>0){const k=Math.floor(2*single/M),s=2*single%M;
    check(M*k*(k-1)/2+s*k<=pairs,'convex integer bound');
  }else check(single===0,'positive side consumption');
  return {saturated:true,stable:true,E,single,pairs,rims};
}
function small(n){
  const c=cube(n),free=[],sum={n,all:2**c.edges.length,free:0,saturated:0,stable:0,maxEdges:0,stableSingle:0,stableCollisions:0,stableHexagons:0};
  for(let h=0;h<sum.all;++h){const a=analyze(c,h,true);if(!a)continue;
    free.push(h);++sum.free;sum.maxEdges=Math.max(sum.maxEdges,pop(h));
    if(a.saturated)++sum.saturated;if(a.stable){++sum.stable;sum.stableSingle+=a.single;sum.stableCollisions+=a.pairs;sum.stableHexagons+=a.rims;}
  }
  return [sum,free];
}
function fourth(free) {
  const a=cube(3), c=cube(4);
  // Enumerate every Q4 graph attaining at least 24 edges. Each three-facet has at most nine.
  const dense=free.filter(h=>pop(h)>=7),cache=new Map(),out={n:4,denseFacetPairs:0,atLeast24:0,maxEdges:0,singleDistribution:{},pairDistribution:{},hexagonDistribution:{}};
  const maxSets = t => {
    if(!cache.has(t)){
      const ok=[];
      for(let v=0;v<256;++v) if(pop(v)>=6 && a.edges.every(([x,y],e)=>!bit(t,e)||!bit(v,x)||!bit(v,y)))ok.push(v);
      cache.set(t,ok);
    }
    return cache.get(t);
  };
  const place=(h,z)=>a.edges.reduce((v,[x,y,d],e)=>bit(h,e)?(v|(1<<c.id(x+8*z,d)))>>>0:v,0);
  for(const lo of dense)for(const hi of dense){
    const m=pop(lo)+pop(hi);if(m<16)continue;++out.denseFacetPairs;
    for(const rungs of maxSets(lo&hi))if(m+pop(rungs)>=24){
      const h=(place(lo,0)|place(hi,1)|(rungs<<24))>>>0;
      const b=analyze(c,h,true);check(b?.stable,'every Q4 optimum exchange-stable');
      ++out.atLeast24;out.maxEdges=Math.max(out.maxEdges,b.E);
      for(const [key,v] of [['singleDistribution',b.single],['pairDistribution',b.pairs],['hexagonDistribution',b.rims]])
        out[key][v]=(out[key][v]||0)+1;
    }
  }
  check(out.maxEdges===24,'Q4 maximum');return out;
}

// Greedily improve in a shuffled edge order. Each iteration increases the edge
// count. The resulting example is independently audited by direct mutations.
function local(n,seed) {
  const c=cube(n),N=c.edges.length,at=c.edges.map((u,e)=>c.faces.filter(f=>f.includes(e)));
  let random=seed, h=0n;
  const rand=k=>{random=(Math.imul(1664525,random)+1013904223)>>>0;return Math.floor(random/4294967296*k);};
  const order=c.edges.map((_,e)=>e);
  for(let i=N-1;i;--i){const k=rand(i+1);[order[i],order[k]]=[order[k],order[i]];}
  while(true){
    for(const q of order) if(!bit(h,q) && !at[q].some(f=>f.every(e=>e===q||bit(h,e)))) h|=1n<<BigInt(q);
    const R=c.edges.map(()=>[]);
    for(const q of order)if(!bit(h,q)){
      const w=at[q].filter(f=>f.every(e=>e===q||bit(h,e)));
      check(w.length>0,'greedy saturation');
      if(w.length===1)for(const e of w[0])if(e!==q)R[e].push(q);
    }
    let improved=false;
    for(const e of order){if(improved)break;
      for(let i=0;i<R[e].length&&!improved;++i)for(const q of R[e].slice(i+1)){
        const p=R[e][i],next=change(h,e,p,q);
        if(!at[p].some(f=>f.every(a=>bit(next,a)))&&!at[q].some(f=>f.every(a=>bit(next,a)))){
          h=next;improved=true;break;
        }
      }
    }
    if(!improved)break;
  }
  return [c,h];
}
function nontrivial(){
  for(let seed=1;seed<=500;++seed){
    const [c,h]=local(5,seed),v=analyze(c,h,false);
    if(v.pairs>0){
      const check2=analyze(c,h,true);check(check2?.pairs===v.pairs,'direct nontrivial replay');
      return {n:5,seed,mask:h.toString(16),...v};
    }
  }
  throw Error('no nontrivial stable fixture');
}
function entropyHosts(c,free) {
  const max=1<<c.edges.length,legal=new Uint8Array(max);
  for(const h of free)legal[h]=1;
  const t={n:Math.log2(c.V),hosts:max,optimalConditionalClasses:0,fourChoiceClasses:0,maxFamily:0};
  for(let U=0;U<max;++U){
    let best=-1,hs=[];
    for(let h=U;;h=(h-1)&U){if(legal[h]){
      const m=pop(h);if(m>best){best=m;hs=[];}
      if(m===best)hs.push(h);
    }if(h===0)break;}
    t.maxFamily=Math.max(t.maxFamily,hs.length);
    let total=0;
    for(const f of c.faces){
      const mask=f.reduce((s,e)=>s|(1<<e),0),groups=new Map();
      for(const h of hs){const ext=h&~mask;if(!groups.has(ext))groups.set(ext,[]);groups.get(ext).push(h);}
      for(const [ext,rows] of groups){
        const allowed=f.filter(e=>bit(U,e)&&!c.faces.some(g=>g!==f&&g.includes(e)&&g.every(a=>a===e||bit(ext,a))));
        const a=allowed.reduce((s,e)=>s|(1<<e),0);
        const patterns=allowed.length===4?f.map(e=>a^(1<<e)):[a];
        check(patterns.length===rows.length&&patterns.every(x=>rows.includes(ext|x)),'local conditional support');
        ++t.optimalConditionalClasses;if(allowed.length===4)++t.fourChoiceClasses;
      }
    }
    for(const h of hs)for(let e=0;e<c.edges.length;++e)if(bit(U,e)&&!bit(h,e)){
      if(c.faces.filter(f=>f.includes(e)&&f.every(k=>e===k||bit(h,k))).length===1)++total;
    }
    check(BigInt(hs.length)**BigInt((t.n-1)*hs.length)>=2n**BigInt(2*total),'exact entropy bound');
  }
  return t;
}
const cases=[1,2,3].map(small);
console.log(JSON.stringify({cube:cases.map(o=>o[0]),q4:fourth(cases[2][1]),local:nontrivial(),entropy:[2,3].map(n=>entropyHosts(cube(n),cases[n-1][1]))},null,2));
