import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {physicalAdj, exactPhysical, vHull} from './verify-pole-physical-skeleton.mjs';
import {rankMod} from './verify-pole-extreme-fibers.mjs';

const here=path.dirname(fileURLToPath(import.meta.url));
const input=JSON.parse(fs.readFileSync(path.join(here,'pole-physical-skeleton-input.json'),'utf8'));
const rep=297,mask=7,graph=physicalAdj();
const sourceRows=exactPhysical(mask,input.find(s=>s.u===mask));
const vertices=vHull(sourceRows,{cap:60000}).V;
if(vertices.length!==5030)throw Error('Physical source size');
const rows=vertices[0].map((_,i)=>vertices[0].map((_,j)=>+(i===j))).concat(sourceRows);
const facetRows=rows.map(row=>new Set(vertices.map((v,i)=>row.reduce((s,x,j)=>s+x*v[j],0)===0?i:-1).filter(i=>i>=0)));
function cell(flag){
  let ids=vertices.map((_,i)=>i);const ancestors=[];
  for(const f of flag){
    const poss=facetRows.map((ss,index)=>({index,ids:ids.filter(i=>ss.has(i))})).filter(q=>q.ids.length&&q.ids.length<ids.length).sort((a,b)=>b.ids.length-a.ids.length);
    const facets=[];
    for(const q of poss)if(!facets.some(t=>q.ids.every(i=>t.set.has(i))))facets.push({...q,set:new Set(q.ids)});
    let apex=-1,least=Infinity;
    for(const i of ids){const cost=facets.reduce((s,h)=>s+(h.set.has(i)?0:h.ids.length**3),0);if(!Number.isSafeInteger(cost))throw Error('Apex integer bound');if(cost<least){least=cost;apex=i;}}
    const F=facets.find(q=>q.index===f);
    if(!F||F.set.has(apex))throw Error('Nonphysical subcell path');
    ids=F.ids;ancestors.push(apex);
  }
  return ids.concat(ancestors);
}
function check(d){
  const ix=cell(d.faces);
  if(ix.join()!==d.original_ids.join())throw Error('Original generators differ');
  const v=ix.map(i=>vertices[i]);
  if(JSON.stringify(v)!==JSON.stringify(d.physical_vertices)||rankMod(v)!==16)throw Error('Physical ranks/identities');
  const n=v.length,W=v.map(q=>q.reduce((s,t)=>s+t,0)),counts=d.tables.map(q=>q.multiplicity);
  if(!counts.length||counts.some(x=>!Number.isSafeInteger(x)||x<=0))throw Error('multiplicities');
  const wt=counts.reduce((a,b)=>a+b,0),max=Math.max(...W);
  if(100*wt*max*max>=Number.MAX_SAFE_INTEGER)throw Error('polarization accumulator bound');
  const zs=[],prices=[];
  for(const [k,t]of d.tables.entries()){
    const Z=t.doubled_halves;
    if(Z.length!==n)throw Error('number of vertex halves');
    const A=[];
    for(let i=0;i<n;i++){
      if(Z[i].length!==16||Z[i].some((z,j)=>!Number.isSafeInteger(z)||z<0||z>2*v[i][j])||Z[i].reduce((a,b)=>a+b,0)!==W[i])throw Error('infeasible half');
      A.push(graph.map(mask=>counts[k]*Z[i].reduce((a,z,j)=>a+((mask>>j&1)?z:0),0)));
    }
    zs.push(Z);prices.push(A);
  }
  let least=Infinity;
  for(let i=0;i<n;i++)for(let j=0;j<=i;j++){
    let coefficient=0;
    for(let k=0;k<counts.length;k++)for(let t=0;t<16;t++)coefficient+=zs[k][i][t]*prices[k][j][t];
    const res=4*W[i]*W[j]*wt-25*coefficient;
    if(res<0||!Number.isSafeInteger(res))throw Error('negative energy coefficient');least=Math.min(least,res);
  }
  if(least!==d.min_residual||n*(n+1)/2!==d.exact_polarized_checks)throw Error('published control count or minimum');
  return {representative:rep,original_facets:d.faces,physical_generators:n,projective_dimension:15,feasible_half_tables:counts.length,positive_table_weights:counts,exact_polarized_inequalities:n*(n+1)/2,minimum_residual:least};
}
const argv=process.argv.slice(2);
if(!argv.length)throw Error('supply one or more physical table packets');
console.log(JSON.stringify(argv.map(file=>check(JSON.parse(fs.readFileSync(path.resolve(file),'utf8')))),null,2));

