import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {replayAmbientWitness} from './ambient-generation.mjs';
export function extractAmbientClauses(A,original,witnesses,check) {
  const initial=new Map(original),clauses=new Map();
  for(const witness of witnesses){
    if(witness.reason!=='above-27')continue;
    const native=new Map(),os=new Map();
    for(const [x,y,d,t,z] of witness.joins){
      if(initial.has(d)){if(initial.get(d)!==t)throw Error('conflict with bare geometry');continue;}
      const axes=[...new Set([d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])].sort((a,b)=>a-b),root=axes[0];
      if(os.has(root)&&os.get(root)!==t)throw Error('inconsistent witness assignments');
      os.set(root,t);for(const e of axes)native.set(e,t);
    }
    const cells=[...os].sort((a,b)=>a[0]-b[0]||a[1]-b[1]),k=JSON.stringify(cells);if(clauses.has(k))continue;
    check(A,[...original,...native],witness);clauses.set(k,{cells,witness});
  }
  const rows=[...clauses.values()].sort((a,b)=>a.cells.length-b.cells.length||JSON.stringify(a.cells).localeCompare(JSON.stringify(b.cells)));
  const nm=r=>r.cells.map(([d,t])=>2187*d+t),out=[],bits=[],firstIndex=new Map();
  for(const r of rows){
    const codes=nm(r),set=new Set(codes);let skip=false;
    for(const x of codes){for(const i of firstIndex.get(x)||[])if(bits[i].every(k=>set.has(k))){skip=true;break;}if(skip)break;}
    if(skip)continue;
    const i=out.length;out.push(r);bits.push(codes);if(codes.length){if(!firstIndex.has(codes[0]))firstIndex.set(codes[0],[]);firstIndex.get(codes[0]).push(i);}
  }
  return out;
}
export function collectAmbientWitnesses(data){
 const out=[];function visit(x){if(!x||typeof x!=='object')return;if(x.reason==='above-27'&&Array.isArray(x.joins)&&Array.isArray(x.seed)){out.push(x);return;}for(const v of Object.values(x))visit(v);}visit(data);return out;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [output,...inputs]=process.argv.slice(2);if(!inputs.length)throw Error('Expected OUTPUT SOURCES...');
 const c=prepare(),witnesses=inputs.flatMap(p=>collectAmbientWitnesses(JSON.parse(readFileSync(p)))),clauses=extractAmbientClauses(c.A,c.initial,witnesses,replayAmbientWitness);
 writeFileSync(output,JSON.stringify({witnesses:witnesses.length,clauses})+'\n');
}
