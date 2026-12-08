'use strict';
const R=require('./rational-observers.js');
const {gcdZ,primitiveZ,divZ}=require('../six-higher-model-nine-projection.js');
const {isolates,S}=require('../six-higher-model-nine-real-census.js');
const id=p=>p.join(',');
function geometry(row){const a=R.mul(R.c(4),R.sq(row.x)),b=R.mul(R.c(4),row.h);return [a,b,R.plus(a,b)];}
function real(f){
 if(!f.length)return [];let q=primitiveZ(f);
 const der=q.slice(1).map((v,i)=>v*BigInt(i+1));if(q.length>1)q=divZ(q,gcdZ(q,der));
 for(const p of [[0n,1n],[1n,-1n],[1n,1n],[2n,1n],[-2n,1n],[-1n,3n]])if(q.length>1){const w=divZ(q,p);if(w)q=w;}
 if(q.length<2)return [];return isolates(q).filter(v=>v[0]>=0n&&v[1]<=S).map(I=>({p:q.map(String),I:I.map(String)}));
}
function rootUnion(){
 const cells=new Map(),common=new Map();
 function include(r){const id=r.I.join(),old=cells.get(id);if(old&&old.p.join()!==r.p.join()){
  const key=[old.p.join(),r.p.join()].sort().join('|');if(!common.has(key)){const g=gcdZ(old.p.map(BigInt),r.p.map(BigInt));common.set(key,new Set(real(g).map(v=>v.I.join())));}
  if(!common.get(key).has(id))throw Error('different roots in the same dyadic cell');}
  if(!old||old.p.length>r.p.length)cells.set(id,r);
 }
 return {include,values:()=>[...cells.values()]};
}
function census(){
 const rows=R.lowBank(),triples=R.genericTriple(rows),pool=new Map(),lookup=new Map();
 for(const a of [...R.old,...rows.flatMap(p=>p.extras)])lookup.set(R.key(a),a);
 function add(a,b){const p=R.sub(a,b)[0];if(p.length>1){const q=primitiveZ(p);pool.set(id(q),q);}}
 const tags=[...lookup.values()];for(let i=0;i<tags.length;i++)for(let j=0;j<i;j++)add(tags[i],tags[j]);
 const hist={};let maximum=0;for(const tr of triples){
  const K=[...R.old,...tr.extra.map(x=>lookup.get(x))],kset=new Set(K.map(R.key)),active=rows.filter(a=>a.extras.every(x=>kset.has(R.key(x))));
  let count=0;
  for(const p of active){const G=geometry(p),g=G.map(x=>kset.has(R.key(x)));count+=g.every(Boolean)?4:g.some(Boolean)?2:1;
   for(const t of G)for(const z of K)add(t,z);}
  hist[count]=(hist[count]||0)+1;maximum=Math.max(maximum,count);
 }
 if(maximum>=9)throw Error('unresolved generic ruler');
 const bins=rootUnion();for(const p of pool.values())for(const r of real(p))bins.include(r);
 return {forms:tags.length,orbits:rows.length,genericTriples:triples.length,genericMaximum:maximum,genericHistogram:hist,polynomials:pool.size,roots:bins.values()};
}
module.exports={census,geometry,real,rootUnion};
