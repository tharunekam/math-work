import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {physicalAdj,exactPhysical,vHull} from './verify-pole-physical-skeleton.mjs';
import {poleOrderList,rankMod} from './verify-pole-extreme-fibers.mjs';
import {adaptiveCatalog,physicalTable} from './verify-pole-296-pyramids.mjs';

const here=path.dirname(fileURLToPath(import.meta.url));
const read=f=>JSON.parse(fs.readFileSync(path.join(here,f),'utf8'));
const rep=Number(process.argv[2]??299),masks={298:63,299:192,300:199},counts={298:14367,299:5638,300:15544};
if(!Object.hasOwn(masks,rep))throw Error('unregistered pole representative');
const mask=masks[rep],cert=read('pole-'+rep+'-physical-cells.json'),source=read('pole-physical-skeleton-input.json').find(x=>x.u===mask);
const rows=exactPhysical(mask,source),adj=physicalAdj(),ord=poleOrderList(adj),opts=adaptiveCatalog(adj,ord);
const V=vHull(rows,{cap:60000}).V;
if(cert.representative!==rep||V.length!==counts[rep])throw Error('unexpected source');
const all=V[0].map((_,i)=>V[0].map((_,j)=>+(i===j))).concat(rows);
const ss=all.map(r=>new Set(V.map((w,i)=>r.reduce((a,x,j)=>a+x*w[j],0)===0?i:-1).filter(i=>i>=0)));
const W=V.map(w=>w.reduce((a,b)=>a+b,0));
const faces=new Map([['',{ids:V.map((_,i)=>i),anc:[]}]]);
function geometry(flag){
  const key=flag.join();if(faces.has(key))return faces.get(key);
  const parent=geometry(flag.slice(0,-1)),ids=parent.ids;
  const raw=ss.map((q,index)=>({index,members:ids.filter(i=>q.has(i))})).filter(q=>q.members.length&&q.members.length!==ids.length).sort((a,b)=>b.members.length-a.members.length);
  const facets=[];for(const q of raw)if(!facets.some(t=>q.members.every(i=>t.set.has(i))))facets.push({...q,set:new Set(q.members)});
  let apex=-1,best=Infinity;
  for(const id of ids){const s=facets.reduce((s,f)=>s+(f.set.has(id)?0:f.members.length**3),0);if(!Number.isSafeInteger(s))throw Error('integer apex bound');if(s<best){best=s;apex=id;}}
  const facet=facets.find(q=>q.index===flag.at(-1));
  if(!facet||facet.set.has(apex))throw Error('invalid opposing facet');
  const out={ids:facet.members,anc:parent.anc.concat(apex)};faces.set(key,out);return out;
}
function verify(cell,literal){
 const g=geometry(cell.faces),ids=g.ids.concat(g.anc),n=ids.length;
 if(rankMod(ids.map(i=>V[i]))!==16)throw Error('not full-dimensional');
 let U,mu;
 if(literal){
   if(ids.join()!==cell.original_ids.join()||JSON.stringify(ids.map(i=>V[i]))!==JSON.stringify(cell.physical_vertices))throw Error('wrong physical source');
   U=cell.tables.map(x=>x.doubled_halves);mu=cell.tables.map(x=>x.multiplicity);
 }else{
   if(g.anc.join()!==cell.apices.join()||n!==cell.rays)throw Error('wrong ancestor');
   const tables=ids.map(i=>physicalTable(V[i],adj,ord,opts).bytes);
   U=cell.controls.map(([k])=>tables.map(buf=>{
     if(!Number.isInteger(k)||k<0||16*k+16>buf.length)throw Error('selector index');
     return buf.subarray(16*k,16*k+16);
   }));
   mu=cell.controls.map(x=>x[1]);
 }
 if(!mu.length||!mu.every(v=>Number.isSafeInteger(v)&&v>0))throw Error('invalid weights');
 const total=mu.reduce((a,b)=>a+b,0);
 if(100*total*Math.max(...ids.map(i=>W[i]))**2>=Number.MAX_SAFE_INTEGER)throw Error('arithmetic bound');
 const A=U.map((t,k)=>t.map((z,i)=>{
   if(z.length!==16||z.some((x,j)=>!Number.isInteger(x)||x<0||x>2*V[ids[i]][j])||z.reduce((a,b)=>a+b,0)!==W[ids[i]])throw Error('half feasibility');
   return adj.map(mask=>z.reduce((a,b,j)=>a+((mask>>j&1)?b:0),0)*mu[k]);
 }));
 const strict=rep===298&&cell.faces.join()==='16';
 let gapNumerator=1,gapDenominator=0,gapPair=[];
 if(strict&&!Number.isSafeInteger(800*total*total*Math.max(...ids.map(i=>W[i]))**4))throw Error('fraction product range');
 let low=Infinity;
 for(let i=0;i<n;i++)for(let j=0;j<=i;j++){
   let e=0;for(let k=0;k<mu.length;k++)for(let h=0;h<16;h++)e+=U[k][i][h]*A[k][j][h];
   const r=4*total*W[ids[i]]*W[ids[j]]-25*e;
   if(!Number.isSafeInteger(r)||r<0)throw Error('negative original coefficient');low=Math.min(low,r);
   if(strict){const d=200*total*W[ids[i]]*W[ids[j]];if(gapDenominator===0||r*gapDenominator<gapNumerator*d){gapNumerator=r;gapDenominator=d;gapPair=[ids[i],ids[j]];}}
 }
 const out={facets:cell.faces,source_rays:n,positive_tables:mu.length,polarized:n*(n+1)/2,min_residual:low};
 if(strict){const gcd=(a,b)=>b?gcd(b,a%b):a,g=gcd(gapNumerator,gapDenominator);out.uniform_gap_from_one_fiftieth=[gapNumerator/g,gapDenominator/g];out.least_gap_ray_pair=gapPair;if(out.uniform_gap_from_one_fiftieth.join()!=='1,2916')throw Error('unexpected uniform bound');}
 return out;
}
const out=cert.original_selector_cells.map(c=>verify(c,false));
if(cert.original_selector_replay){
 for(const [j,x] of out.entries()){
  const prior=cert.original_selector_replay[j];
  if(x.facets.join()!==prior.faces.join()||x.source_rays!==prior.rays||x.positive_tables!==prior.positive_tables||x.polarized!==prior.polarized||x.min_residual!==prior.least)throw Error('different original-selector receipt');
 }
}
if(cert.literal_cell){
 const lit=verify(cert.literal_cell,true),e=cert.literal_replay;
 if(lit.facets.join()!==e.path.join()||lit.source_rays!==e.physical_generators||lit.positive_tables!==e.physical_tables||lit.polarized!==e.polarized_comparisons||lit.min_residual!==e.minimum)throw Error('different literal receipt');
 out.push(lit);
}
for(let i=0;i<out.length;i++)for(let j=0;j<out.length;j++)if(i!==j&&out[i].facets.every((v,k)=>v===out[j].facets[k]))throw Error('nested cell');
console.log(JSON.stringify({representative:rep,physical_source_rays:V.length,verified_full_dimensional_cells:out.length,exact_polarized_inequalities:out.reduce((s,x)=>s+x.polarized,0),cells:out},null,2));
