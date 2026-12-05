import {readFileSync,writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {dirname,join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {prepare,propagatePoint} from './screen-bare-p1.mjs';
import {translatedFragmentScreen} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
import {findAmbientObstruction} from './ambient-generation.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
export function lastPeriodPoints(ctx,base,model) {
 const {A,absolute,initial,glue,propagate,physical,clauses,probe}=ctx;
 const extras=model.filter(x=>!base.includes(x));if(extras.length!==18)throw Error('Expected 18 exceptional optional points');
 return extras.map(x=>{
  const r=propagate(x,base,physical,absolute,initial,glue,A,()=>false),D=new Map(initial);
  for(const [d,t] of r.signSteps)for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])D.set(e,t);
  const literals=new Set([...D].map(([d,t])=>2187*Math.min(d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)])+t));
  let end=r.terminal;if(!end){const row=clauses.find(c=>c.cells.every(k=>literals.has(k)));if(row)end=['checked-ambient-clause',row.cells];}
  if(!end){const witness=probe(A,[...D],1).witnesses[0];if(witness)end=['ambient-overflow',witness];}
  return {x,points:r.points,steps:r.signSteps,terminal:end};
 });
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [bank,output]=process.argv.slice(2);if(!output)throw Error('Expected CLAUSE_MANIFEST OUTPUT');
 const read=p=>JSON.parse(readFileSync(p)),c=prepare(),hash=s=>createHash('sha256').update(s).digest('hex'),A=c.A;
 const d=382,model=[...new Set(c.base.flatMap(x=>[x,A.plus(x,d),A.minus(x,d)]))].sort((a,b)=>a-b);
 const m=read(bank),clauses=m.blocks.flatMap(b=>read(join(dirname(bank),b.path)).rows);if(hash(JSON.stringify(clauses))!==m.canonical_sha256)throw Error('Global clause archive mismatch');
 const path='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json';
 const abs=inflateSync(Buffer.from(read(path).bitmask_zlib_base64,'base64'));if(hash(abs)!=='25844c402366d5525b036863500e6b0c738f8dbc83e12b1f1ae90c6715813048')throw Error('Signed mask mismatch');
 const rows=lastPeriodPoints({A,absolute:abs,initial:c.initial,glue:translatedFragmentScreen(c.fragments,c.physical),propagate:propagatePoint,physical:c.row,clauses,probe:makeAmbientProbe(findAmbientObstruction,clauses.map(c=>c.witness.seed))},c.base,model);
 writeFileSync(output,JSON.stringify({sample:323,fragment:2,removed_period:382,rows})+'\n');
}
