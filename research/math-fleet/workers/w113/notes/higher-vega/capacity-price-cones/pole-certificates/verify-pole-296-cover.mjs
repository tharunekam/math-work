import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import {physicalAdj,exactPhysical,vHull} from './verify-pole-physical-skeleton.mjs';

const dir=path.dirname(fileURLToPath(import.meta.url));
const read=name=>JSON.parse(fs.readFileSync(path.join(dir,name),'utf8'));
const data=read('pole-296-pyramid-certificates.json');
const source=read('pole-physical-skeleton-input.json').find(v=>v.u===0);
const supplied=read('pole-296-pyramid-replay.json');
const rows=exactPhysical(0,source);
const points=vHull(rows,{cap:60000}).V;
if(points.length!==5237 || points[2160].join()!==data.apex_weights.join()) throw new Error('Physical source differs');
const units=points[0].map((_,i)=>points[0].map((_,j)=>+(i===j)));
const supports=units.concat(rows).map(row=>new Set(points.map((w,i)=>row.reduce((s,x,h)=>s+x*w[h],0)===0?i:-1).filter(i=>i>=0)));
const nodes=new Map(data.subdivisions.map(q=>[q.faces.join(),q]));
const leaves=new Map(data.cells.map(q=>[q.faces.join(),q]));
const unseen=[];
const reachedNodes=new Set(),reachedLeaves=new Set();
function walk(key,indices,apices){
  const text=key.join(),leaf=leaves.get(text),node=nodes.get(text);
  if(leaf){
    if(node||leaf.apices.join()!==apices.join())throw new Error('Incorrect ancestry');
    reachedLeaves.add(text);
    return;
  }
  if(!node){unseen.push(key);return;}
  if(!indices.includes(node.apex))throw new Error('Apex lies outside the face');
  reachedNodes.add(text);
  const faces=supports.map((S,i)=>({i,ids:indices.filter(v=>S.has(v))})).filter(q=>q.ids.length&&q.ids.length<indices.length).sort((a,b)=>b.ids.length-a.ids.length);
  const outer=[];
  for(const q of faces)if(!outer.some(f=>q.ids.every(i=>f.set.has(i))))outer.push({...q,set:new Set(q.ids)});
  const opposite=outer.filter(f=>!f.set.has(node.apex));
  if(!opposite.length||opposite.map(f=>f.i).join()!==node.children.join())throw new Error('Incomplete facet fan');
  for(const f of opposite)walk(key.concat(f.i),f.ids,apices.concat(node.apex));
}
walk([],points.map((_,i)=>i),[]);
if(nodes.size!==data.subdivisions.length||leaves.size!==data.cells.length||reachedNodes.size!==nodes.size||reachedLeaves.size!==leaves.size)throw new Error('Unexpected proof node');
if(JSON.stringify(unseen)!==JSON.stringify(supplied.unresolved)||supplied.complete!==(unseen.length===0))throw new Error('Unresolved-face record differs');
const proof=spawnSync(process.execPath,[path.join(dir,'verify-pole-296-pyramids.mjs')],{encoding:'utf8',maxBuffer:30_000_000});
if(proof.status!==0)throw new Error(proof.stderr||'Original physical readback failed');
const actual=JSON.parse(proof.stdout);
if(actual.checked_cells!==supplied.checked_cells||actual.polarized_checks!==supplied.polarized_checks||JSON.stringify(actual.cells)!==JSON.stringify(supplied.cells))throw new Error('Physical receipt differs');
console.log(JSON.stringify({representative:296,dimension:15,complete:unseen.length===0,source_rays:points.length,projective_cells:leaves.size,pulling_subdivisions:nodes.size,exact_polarized_checks:actual.polarized_checks,unresolved:unseen},null,2));

