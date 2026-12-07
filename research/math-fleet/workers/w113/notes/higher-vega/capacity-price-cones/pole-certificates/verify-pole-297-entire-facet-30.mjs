import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import {physicalAdj,exactPhysical,vHull} from './verify-pole-physical-skeleton.mjs';
import {rankMod} from './verify-pole-extreme-fibers.mjs';
const here=path.dirname(fileURLToPath(import.meta.url));
const input=JSON.parse(fs.readFileSync(path.join(here,'pole-physical-skeleton-input.json'),'utf8')).find(p=>p.u===7);
const rows=exactPhysical(7,input),V=vHull(rows,{cap:60000}).V;
const all=V.map((_,i)=>i),tests=V[0].map((_,i)=>V[0].map((_,j)=>+(i===j))).concat(rows);
const marks=tests.map(row=>new Set(all.filter(i=>V[i].reduce((a,x,j)=>a+x*row[j],0)===0)));
function star(ids){
  const raw=marks.map((set,tag)=>({tag,ids:ids.filter(i=>set.has(i))})).filter(f=>f.ids.length&&f.ids.length!==ids.length).sort((a,b)=>b.ids.length-a.ids.length);
  const facets=[];
  for(const f of raw)if(!facets.some(g=>f.ids.every(i=>g.set.has(i))))facets.push({...f,set:new Set(f.ids)});
  let apex=null,min=Infinity;
  for(const i of ids){const cost=facets.reduce((s,f)=>s+(f.set.has(i)?0:f.ids.length**3),0);if(!Number.isSafeInteger(cost))throw Error('apex range');if(cost<min){min=cost;apex=i;}}
  return {apex,opposite:facets.filter(f=>!f.set.has(apex))};
}
const root=star(all),f=root.opposite.find(q=>q.tag===30),parent=star(f.ids),tags=parent.opposite.map(x=>x.tag).sort((a,b)=>a-b);
if(V.length!==5030||root.apex!==1822||parent.apex!==1820||f.ids.length!==804||tags.join()!=='18,22,23,24,26,31,32,41'||rankMod(f.ids.concat(root.apex).map(i=>V[i]))!==16)throw Error('unexpected original [30] topology');
const original=[22,24,31,32],large=[18,23,26,41];
const packetName=i=>original.includes(i)?'pole-297-facets-30-'+i+'.json':'pole-297-facets-30-'+i+'-exact.json'+([18,26].includes(i)?'.gz.b64':'');
function run(verifier,files){const r=spawnSync(process.execPath,[path.join(here,verifier),...files],{cwd:here,encoding:'utf8',maxBuffer:32*1024*1024});if(r.status!==0)throw Error(verifier+' failed: '+r.stderr);return JSON.parse(r.stdout);}
const passed=run('verify-pole-297-assignment.mjs',original.map(packetName));
for(const i of large)passed.push(run('verify-pole-297-large-weights.mjs',[packetName(i)]));
const receipts=passed.map(r=>{const i=r.original_facets[1],cell=parent.opposite.find(q=>q.tag===i),rays=cell.ids.length+2;if(r.representative!==297||r.original_facets.length!==2||r.original_facets[0]!==30||r.physical_generators!==rays||r.exact_polarized_inequalities!==rays*(rays+1)/2||r.projective_dimension!==15)throw Error('original subcone receipt');return {second_facet:i,generators:rays,polarized:r.exact_polarized_inequalities};}).sort((a,b)=>a.second_facet-b.second_facet);
if(receipts.map(r=>r.second_facet).join()!==tags.join())throw Error('incomplete fan');
console.log(JSON.stringify({representative:297,facet:30,original_region_generators:805,projective_dimension:15,original_pulling_apices:[root.apex,parent.apex],full_dimensional_children:receipts.length,fully_verified_polarized_positions:receipts.reduce((s,r)=>s+r.polarized,0),receipts},null,2));
