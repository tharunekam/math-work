import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {rootedPrior} from './verify-primary-physical-third.mjs';
import {inputs} from '../search-optional.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const digest=b=>createHash('sha256').update(b).digest('hex');
const pop=b=>{let n=0;for(let x of b)while(x){x&=x-1;n++;}return n;};

export function enumerateMarkedOrbits(g,cat) {
 const {N,add,sub,rep}=g, marks=cat.specification.map(tri=>{
   const p=tri.map((r,j)=>3*cat.rows[r].reduce((n,x)=>3*n+x,0)+(cat.phases[r]+Number(j===2))%3);
   const values=[rep[sub(p[0],p[1])],rep[sub(p[0],p[2])],rep[sub(p[1],p[2])],rep[add(p[0],add(p[1],p[2]))]];
   return values.sort((a,b)=>a-b);
 });
 if(new Set(marks.flat()).size!==144)throw Error('Native marked supports overlap');
 const lines=new Map();
 for(let s=0;s<marks.length;s++)for(const x of marks[s])for(let y=1;y<N;y++)if(rep[y]===y&&y!==x){
   const dirs=[x,y,rep[add(x,y)],rep[sub(x,y)]].sort((a,b)=>a-b),key=N*dirs[0]+dirs[1];
   let rec=lines.get(key);if(!rec)lines.set(key,rec={dirs,marks:new Set()});rec.marks.add(s);
 }
 return {marks,lines};
}

export function signedNativeCeiling(g,catalogue,bank,allowedNative19,prior) {
 const {N,opp}=g,{marks,lines}=enumerateMarkedOrbits(g,catalogue),out=prior.slice();
 const occurs=Array.from({length:36},()=>new Set()),counts=Array(36).fill(0);
 for(const r of bank){
   if(r.support===19&&!allowedNative19.has(r.id))continue;
   if(marks[r.support].some(d=>!r.space.includes(d)))throw Error('Native support not in stated space');
   counts[r.support]++;for(const[d,t]of r.cells)occurs[r.support].add(N*d+t);
 }
 if(counts.some(v=>!v))throw Error('An entire marked support is empty; certify it before aggregating');
 const delta=[],matched=Array(37).fill(0);let added=0;
 for(const {dirs,marks:owners} of lines.values()){
   matched[owners.size]++;for(const hole of dirs){
    const axes=dirs.filter(x=>x!==hole);
    for(const t of [hole,opp[hole]]){
     const owner=[...owners].find(s=>!occurs[s].has(axes[0]*N+t));
     if(owner===undefined)continue;
     for(const d of axes)if(occurs[owner].has(d*N+t))throw Error('Incomplete table orbit');
     const missing=[];for(const d of axes){const j=N*d+t;if(!(out[j>>3]>>(j&7)&1)){out[j>>3]|=1<<(j&7);missing.push(d);}}
     if(missing.length){added+=missing.length;delta.push([axes[0],t,owner,missing]);}
    }
   }
 }
 return {out,counts,delta,added,lines:lines.size,native_support_intersections:matched};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href) {
 const [rel]=process.argv.slice(2),rec=read(rel),ledger=read('./'+rec.manifest),cat=read('../../fixed-host-quotient.json').catalogue;
 const masks=[],old=[];for(const [j,k] of [1660,1664].entries()){
  const E=inputs(k),g={...E.G,F:3481,D:E.baseDefects},{bits,bank}=rootedPrior(k,g),m=ledger.primary_models[j];
  assert.equal(m.primary,k);const allowed=new Set(m.unclassified.map(r=>r[1]));
  const q=signedNativeCeiling(g,cat,bank,allowed,bits),expected=rec.models[j];
  assert.deepEqual(q.delta,expected.delta);assert.deepEqual(q.counts,expected.native_counts);
  assert.equal(q.added,expected.new_cells);assert.equal(q.lines,rec.projective_lines);
  assert.deepEqual(q.native_support_intersections,rec.native_support_intersections);assert.equal(digest(q.out),expected.hash);assert.equal(pop(q.out),expected.population);
  masks.push(q.out);old.push(bits);
 }
 const common=Uint8Array.from(masks[0],(x,i)=>x&masks[1][i]);
 assert.equal(digest(common),rec.common_hash);assert.equal(pop(common),rec.common_count);
 console.log(JSON.stringify({lines:rec.projective_lines,current:rec.common_count,verified:rec.common_hash}));
}
