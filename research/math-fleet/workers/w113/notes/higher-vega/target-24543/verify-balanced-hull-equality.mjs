import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalAdj,blocks} from '../capacity-price-cones/generate-price-forest.mjs';
import {pentagonParts} from './weighted-pentagon-menu.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url))),source=read('price-forest.json');
const nb=blocks({sites:source.sites},physicalAdj()).nb,n=nb.length;
const sum=v=>v.reduce((s,x)=>s+x,0),dot=(a,b)=>a.reduce((s,x,k)=>s+x*b[k],0),gradient=y=>nb.map(r=>y.reduce((u,a,k)=>u+a*((r>>k)&1),0));
function half(cap,code){assert.ok(Number.isSafeInteger(code)&&code>=0);const m=Math.floor(code/(n+1)),p=code%(n+1);
 assert.ok(m<2**n);const y=cap.map((v,k)=>(m>>k&1)?2*v:0);
 if(p<n){assert.equal(m>>p&1,0);y[p]=sum(cap)-sum(y);assert.ok(y[p]>0&&y[p]<2*cap[p]);}
 assert.equal(sum(y),sum(cap));assert.ok(y.every((v,k)=>0<=v&&v<=2*cap[k]));return y;
}
// Starting from the empty graph, add each vertex, then retain only maximal cliques.
// Every new clique containing v extends a subset of an old maximal clique intersected with N(v).
function maximal(vertices,zero){
 let C=[[]];
 for(const x of vertices){
  const candidate=new Map();
  for(const group of C)for(const q of [group,[...group.filter(i=>zero(i,x)),x]])candidate.set(q.join(','),q);
  const list=[...candidate.values()].sort((a,b)=>b.length-a.length),kept=[];
  for(const group of list)if(!kept.some(other=>group.every(i=>other.includes(i))))kept.push(group);
  C=kept;
 }
 return C;
}
const totals={signed_cones:0,empty_hulls:0,initial_cliques:0,policy_nodes:0,balanced_terminal_faces:0,extra_integer_pair_controls:0,largest_corner_count:0,largest_clique:0,maximum_refinements:0};
for(let h=0;h<6;h++){
 const file=read('all-sharp-cut-'+h+'.json'),raw=read('balanced-hull-equality-policies-'+h+'.json');assert.equal(raw.length,file.length);
 for(let at=0;at<file.length;at++){
  const row=file[at],V=row.vertices,S=V.map(sum),Y=V.map(v=>row.labelsByVector[v.join(',')]),D=Y.map(p=>p.map(gradient)),M=raw[at],known=new Map(),used=new Set();
  const original=(i,j)=>8*S[i]*S[j]-25*(dot(D[i][0],Y[j][0])+dot(D[i][1],Y[j][1]));
  const all=V.map((_,i)=>i);if(!all.length){assert.equal(Object.keys(M).length,0);totals.signed_cones++;totals.empty_hulls++;continue;}for(const i of all)for(const j of all)assert.ok(original(i,j)>=0);
  const C=maximal(all,(i,j)=>original(i,j)===0);totals.initial_cliques+=C.length;totals.signed_cones++;totals.largest_corner_count=Math.max(totals.largest_corner_count,all.length);
  function visit(T){
   assert.ok(T.length);const key=T.join(',');if(known.has(key))return known.get(key);
   totals.largest_clique=Math.max(totals.largest_clique,T.length);
   const cap=nb.map((_,b)=>T.reduce((s,i)=>s+V[i][b],0)),parts=pentagonParts(cap,nb);
   if(parts){
    for(const i of T)for(const group of parts)assert.equal(5*sum(group.map(b=>V[i][b])),S[i]);
    totals.balanced_terminal_faces++;known.set(key,0);return 0;
   }
   assert.ok(Object.hasOwn(M,key),'uncovered physical face '+row.index+':'+key);used.add(key);
   const codes=M[key];assert.equal(codes.length,T.length);const labels=new Map(T.map((i,k)=>[i,half(V[i],codes[k])])),d=new Map(T.map(i=>[i,gradient(labels.get(i))]));
   const g=(i,j)=>4*S[i]*S[j]-25*dot(d.get(i),labels.get(j));
   for(let a=0;a<T.length;a++)for(let b=0;b<=a;b++){assert.ok(g(T[a],T[b])>=0);totals.extra_integer_pair_controls++;}
   const admissible=T.filter(i=>g(i,i)===0);
   const lower=maximal(admissible,(i,j)=>g(i,j)===0).filter(t=>t.length);
   assert.ok(lower.every(child=>child.length<T.length));let depth=1;
   for(const child of lower)depth=Math.max(depth,1+visit(child));
   totals.policy_nodes++;known.set(key,depth);return depth;
  }
  for(const c of C)totals.maximum_refinements=Math.max(totals.maximum_refinements,visit(c));
  assert.equal(used.size,Object.keys(M).length);
 }
}
assert.equal(totals.signed_cones,238);assert.equal(totals.policy_nodes,1065);assert.equal(totals.balanced_terminal_faces,1600);
console.log(JSON.stringify({node:process.version,...totals}));
