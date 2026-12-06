#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
const here=path.dirname(fileURLToPath(import.meta.url));
const [repository,...extra]=process.argv.slice(2);
if(!repository||extra.length)throw Error('usage: node verify.mjs PATH_TO_MATH_WORK');
const c=JSON.parse(fs.readFileSync(path.join(here,'certificate.json'),'utf8'));
function read(ref,file,oid){
  const buf=execFileSync('git',['-C',repository,'cat-file','blob',ref+':'+file]);
  const actual=createHash('sha1').update('blob '+buf.length+'\0').update(buf).digest('hex');
  if(actual!==oid)throw Error(file);
  return JSON.parse(buf);
}
const root='research/math-fleet/workers/w160/vega16/ten/';
const ref='33334d0964312d7150f69a3bd18124ceb5e2d5ef';
const P=read(ref,root+'polytope.json',c.geometry.poly);
const T=read(ref,root+'triangulation.json',c.geometry.tri);
const native=read(c.native_ledger,c.native_ledger_path,c.native_ledger_blob);
function verify(certificate, polytope, triangulation, native) {
  function ensure(condition, detail) { if (!condition) throw Error(detail); }
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const ids = certificate.original_ids;
  const accepted = new Set(native.completed_ids);
  ensure(accepted.size===960 && ids.length===46 && new Set(ids).size===46,'ledger size');
  ensure(equal(ids,Array.from({length:1006},(_,i)=>i).filter(i=>!accepted.has(i))),'ledger complement');
  const p=certificate.action;
  ensure(p.length===10 && p.every((j,i)=>Number.isInteger(j)&&j>=0&&j<10&&p[j]===i),'involution');
  const G=polytope.graphs.find(g=>g.key===polytope.target);
  const key=(i,j)=>[i,j].sort((a,b)=>a-b).join('/');
  const edges=new Set(G.edges.map(([i,j])=>key(i,j)));
  ensure(edges.size===17 && G.edges.every(([i,j])=>edges.has(key(p[i],p[j]))),'graph');
  const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0n);
  const coord=Object.fromEntries(ids.map(id=>[id,triangulation.simplices[id].map(v=>polytope.vertices[v].map(BigInt))]));
  function determinant(matrix) {
    const a=matrix.map(row=>row.slice());
    let previous=1n,sign=1n;
    for(let i=0;i<9;i++) {
      let pivot=i;
      while(pivot<10 && a[pivot][i]===0n) pivot++;
      if(pivot===10) return 0n;
      if(pivot!==i){[a[i],a[pivot]]=[a[pivot],a[i]];sign=-sign;}
      const h=a[i][i];
      for(let b=i+1;b<10;b++) for(let d=i+1;d<10;d++){
        const x=a[b][d]*h-a[b][i]*a[i][d];ensure(x%previous===0n,'exact minor');
        a[b][d]=x/previous;
      }
      previous=h;
    }
    return sign*a[9][9];
  }
  for(const id of ids){
    ensure(coord[id].length===10 && coord[id].every(v=>v.length===10&&v.reduce((a,b)=>a+b,0n)===60n),'weights');
    ensure(determinant(coord[id])!==0n,'full rank '+id);
  }
  const images=Object.fromEntries(ids.map(id=>[id,coord[id].map(v=>p.map(i=>v[i]))]));
  const norm=certificate.normals.map(row=>row.map(BigInt));
  const intersect=new Map();
  for(const [s,t,ws,wt] of certificate.intersections) {
    const tag=s+','+t;ensure(!intersect.has(tag)&&ids.includes(s)&&ids.includes(t),'intersection index');
    const a=ws.map(BigInt),b=wt.map(BigInt);
    ensure(a.length===10 && b.length===10 && [...a,...b].every(x=>x>0n),'strict interior');
    ensure(a.reduce((x,y)=>x+y)===b.reduce((x,y)=>x+y),'equal barycentric mass');
    for(let k=0;k<10;k++)ensure(dot(a,images[s].map(v=>v[k]))===dot(b,coord[t].map(v=>v[k])),'common point '+tag);
    intersect.set(tag,true);
  }
  let separated=0;
  ensure(certificate.separators.length===46 && certificate.separators.every(r=>r.length===46),'index dimensions');
  for(const [i,s] of ids.entries())for(const [j,t] of ids.entries()){
    const n=certificate.separators[i][j], tag=s+','+t;
    if(n===-1){ensure(intersect.has(tag),'intersection missing');continue;}
    ensure(!intersect.has(tag)&&Number.isInteger(n)&&n>=0&&n<norm.length&&norm[n].length===10,'normal');
    const a=images[s].map(v=>dot(v,norm[n])), b=coord[t].map(v=>dot(v,norm[n]));
    ensure(a.every(x=>x<=0n)&&a.some(x=>x<0n)&&b.every(x=>x>=0n),'separation '+tag);
    separated++;
  }
  ensure(separated+intersect.size===46*46,'pair completeness');
  const conflicts=[...intersect.keys()].map(s=>s.split(',').map(Number));
  ensure(conflicts.every(([i,j])=>intersect.has(j+','+i)),'reciprocal');
  const loops=conflicts.filter(([i,j])=>i===j).map(e=>e[0]).sort((a,b)=>a-b);
  const simple=conflicts.filter(([i,j])=>i<j);
  const old = new Set(certificate.old_geometric);
  const isBasis = values => values.every(x=>ids.includes(x))&&new Set(values).size===values.length &&
    conflicts.every(([i,j])=>values.includes(i)||values.includes(j));
  let used=new Set(loops);
  for(const [i,j] of certificate.matching){
    ensure(i!==j && intersect.has(i+','+j) && !used.has(i)&&!used.has(j),'disjoint lower bound');
    used.add(i);used.add(j);
  }
  const min=certificate.minimum_basis, ordinary=certificate.ordinary_only_basis;
  ensure(isBasis(min) && min.length===loops.length+certificate.matching.length,'unrestricted optimum');
  ensure(isBasis(ordinary) && ordinary.every(n=>!old.has(n)),'ordinary upper bound');
  for (const row of certificate.other_bases) {
    ensure(isBasis(row.required) && row.required.length===row.size &&
      row.required.filter(i=>old.has(i)).length<=row.old_budget,'intermediate selection');
  }
  const forced=new Set(loops);
  for(const [i,j] of simple){if(old.has(i))forced.add(j);if(old.has(j))forced.add(i);}
  ensure([...forced].every(n=>!old.has(n)),'old conflict');
  const disjointEdge=simple.some(([i,j])=>!forced.has(i)&&!forced.has(j));
  ensure(ordinary.length===forced.size+(disjointEdge?1:0),'ordinary optimum');
  return {all:ids.length,full_rank:ids.length,ordered_pairs:46*46,separated,
    ordered_interior_intersections:intersect.size,distinct_conflict_edges:simple.length,loops,
    minimum:min.length,ordinary_minimum:ordinary.length,forced_ordinary:forced.size,
    further_ordinary_edge:disjointEdge,largest_barycentric_coefficient:Math.max(...certificate.intersections.flatMap(e=>[...e[2],...e[3]]))};
}
const out=verify(c,P,T,native);
const expected=JSON.parse(fs.readFileSync(path.join(here,'replay.json'),'utf8'));
if(JSON.stringify(out)!==JSON.stringify(expected))throw Error('output differs');
console.log(JSON.stringify(out));
