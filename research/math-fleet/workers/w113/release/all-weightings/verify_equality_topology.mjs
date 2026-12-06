import assert from 'node:assert/strict';
import fs from 'node:fs';
import { createHash } from 'node:crypto';

function analyze(data,rows){
  const V=Array.from({length:13},(_,i)=>i);
  const bits=m=>V.filter(i=>m>>i&1);
  const masks=data.cert.map(r=>r.support).sort((a,b)=>a-b);
  const records=new Map(data.cert.map(r=>[r.support,r.classes]));
  const dimension=m=>bits(m).length-5;
  const require=(ok,reason)=>{if(!ok)throw Error(reason);};
  for(const [m,C] of records){
    require(C.length===5&&C.every(x=>x>0),'empty class');
    require(C.reduce((s,x)=>s|x,0)===m&&C.reduce((s,x)=>s+bits(x).length,0)===bits(m).length,'partition');
    C.forEach((A,j)=>bits(A).forEach(u=>require((rows[u]&m)===(C[(j+1)%5]|C[(j+4)%5]),'physical edges')));
    for(const i of bits(m)){
      const t=m^(1<<i);
      if(!records.has(t)){require(C.some(A=>A===1<<i),'unrecorded product facet');continue;}
      require(C.every(A=>records.get(t).includes(A&t)),'common facet classes');
    }
  }
  function collapse(keys,facets,dim,compare){
    const live=new Set(keys),upper=new Map(keys.map(k=>[k,new Set()]));
    for(const k of keys)for(const f of facets(k))upper.get(f).add(k);
    const pairs=[],order=keys.slice().sort(compare);
    for(let d=3;d>=1;d--)for(;;){
      let pair;
      for(const f of order){
        if(!live.has(f)||dim(f)!==d-1)continue;
        const U=[...upper.get(f)].filter(k=>live.has(k));
        if(U.length===1&&[...upper.get(U[0])].every(k=>!live.has(k))){pair=[f,U[0]];break;}
      }
      if(!pair)break;
      pairs.push(pair);
      for(const k of pair)live.delete(k);
    }
    return {pairs,left:[...live]};
  }
  const direct=collapse(masks,m=>bits(m).map(i=>m^(1<<i)).filter(f=>records.has(f)),dimension,(a,b)=>a-b);
  const vertices=direct.left.filter(m=>dimension(m)===0);
  const edges=direct.left.filter(m=>dimension(m)===1).map(m=>[m,...vertices.filter(v=>(m&v)===v)]);
  require(direct.left.length===66&&vertices.length===31&&edges.length===35&&edges.every(e=>e.length===3),'labelled core');
  let best=null;
  for(const root of vertices){
    const parents=new Map([[root,[null,null]]]),queue=[root];
    for(let k=0;k<queue.length;k++)for(const [e,a,b] of edges){
      const v=queue[k],w=v===a?b:v===b?a:null;
      if(w!==null&&!parents.has(w)){parents.set(w,[v,e]);queue.push(w);}
    }
    require(parents.size===31,'disconnected graph');
    const tree=[...parents.values()].map(v=>v[1]).filter(v=>v!==null);
    const tail=v=>{const path=[v];while(parents.get(v)[0]!==null){v=parents.get(v)[0];path.push(v);}return path;};
    const loops=[];
    for(const [e,a,b] of edges.filter(v=>!tree.includes(v[0]))){
      const P=tail(a),Q=tail(b);
      while(P.length>1&&Q.length>1&&P.at(-2)===Q.at(-2)){P.pop();Q.pop();}
      const cycle=P.concat(Q.slice(0,-1).reverse(),[a]);
      const path=cycle.slice(1).map((v,i)=>v|cycle[i]);
      require(path.every(k=>edges.some(e=>e[0]===k))&&path.filter(k=>!tree.includes(k)).join()===String(e),'fundamental loop');
      loops.push({non_tree_edge:e,vertices:cycle,edges:path});
    }
    const length=loops.reduce((n,g)=>n+g.edges.length,0);
    if(!best||length<best.length)best={root,length,tree:tree.sort((a,b)=>a-b),loops};
  }
  const permutations=[],partial=V.map(()=>-1),degrees=rows.map(v=>bits(v).length);
  function extend(used){
    let target=null,choices=null;
    for(const i of V)if(partial[i]<0){
      const next=V.filter(j=>!(used>>j&1)&&degrees[i]===degrees[j]&&V.every(k=>partial[k]<0||(rows[i]>>k&1)===(rows[j]>>partial[k]&1)));
      if(!next.length)return;
      if(!choices||next.length<choices.length){target=i;choices=next;}
    }
    if(!choices){permutations.push(partial.slice());return;}
    for(const j of choices){partial[target]=j;extend(used|1<<j);partial[target]=-1;}
  }
  extend(0);
  require(permutations.length===8,'original automorphism group');
  const action=(g,m)=>bits(m).reduce((s,i)=>s|(1<<g[i]),0);
  const sign=a=>a.reduce((s,x,i)=>a.slice(0,i).reduce((t,y)=>y>x?-t:t,s),1);
  const group=permutations.map(g=>{
    const tr=[0,0,0,0],fixed=[0,0,0,0];
    for(const [m,C] of records)if(action(g,m)===m){
      const map=C.map(x=>C.indexOf(action(g,x)));
      require(!map.includes(-1),'class action');
      fixed[dimension(m)]++;tr[dimension(m)]+=sign(bits(m).map(i=>g[i]))*sign(map);
    }
    const H1=1-tr[0]+tr[1]-tr[2]+tr[3];
    return {permutation:g,fixed,cellular_trace:tr,H1};
  });
  const images=new Map(masks.map(m=>[m,permutations.map(g=>action(g,m))]));
  const lex=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const canonical=chain=>{let k=chain;for(let u=0;u<8;u++){const v=chain.map(m=>images.get(m)[u]);if(lex(v,k)<0)k=v;}return k;};
  const upper=new Map(masks.map(m=>[m,masks.filter(q=>q!==m&&(m&q)===m)]));
  const orbits=new Map(),counts=[0,0,0,0];
  function chains(path){
    counts[path.length-1]++;
    const s=canonical(path);orbits.set(s.join(','),s);
    for(const m of upper.get(path.at(-1)))chains(path.concat([m]));
  }
  for(const m of masks)chains([m]);
  const keys=[...orbits.keys()];
  const qdim=k=>orbits.get(k).length-1;
  const facets=k=>{const c=orbits.get(k);return c.length===1?[]:c.map((_,i)=>canonical(c.filter((_,j)=>i!==j)).join(','));};
  const quotient=collapse(keys,facets,qdim,(a,b)=>lex(orbits.get(a),orbits.get(b)));
  require(quotient.left.join()==='3693'&&quotient.pairs.length===262,'nontrivial quotient');
  return {labelled_fvector:[0,1,2,3].map(d=>masks.filter(m=>dimension(m)===d).length),
    labelled:direct,graph:{vertices,edges},spanning_tree:best,group,subdivision:counts,
    orbit_fvector:[0,1,2,3].map(d=>keys.filter(k=>qdim(k)===d).length),quotient};
}

const read=name=>fs.readFileSync(new URL(name,import.meta.url));
const original=read('../../notes/vega-uniform/cycle-envelope/three-pentagon-halves/cyclic-fibres.json');
assert.equal(createHash('sha256').update(original).digest('hex'),'5614a658303066b712cbd7391fa018cc8da286fca1bc1183c08b12a07b2af4d9');
const rows=[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392];
const actual=analyze(JSON.parse(original),rows);
assert.deepEqual(actual,JSON.parse(read('equality-topology-certificates.json')));
console.log(JSON.stringify({labelled:actual.labelled_fvector,elementaryCollapses:actual.labelled.pairs.length,freeGenerators:actual.spanning_tree.loops.length,quotient:actual.orbit_fvector,quotientCollapses:actual.quotient.pairs.length,quotientFinal:actual.quotient.left}));
