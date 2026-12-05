import {readFileSync,writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {dirname,join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {prepare,propagatePoint} from './screen-bare-p1.mjs';
import {translatedFragmentScreen} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
import {findAmbientObstruction} from './ambient-generation.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
export function projectSignedGridPoints(ctx,root) {
 const {A,initial,allowed,absolute,glue,propagate,probe,clauses}=ctx,N=2187,orig=new Map(initial),flags=Uint8Array.from(allowed,x=>x?0:2);
 const orbit=(d,t)=>[d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]];
 for(const [d,t] of root.signs)for(const e of orbit(d,t)){if(orig.has(e)&&orig.get(e)!==t)throw Error('Invalid initial signs');orig.set(e,t);}
 const results=[],points=new Set(root.points),baseCount=new Uint8Array(N);
 for(let i=1;i<root.points.length;i++)for(let j=0;j<i;j++)baseCount[A.axis(root.points[i],root.points[j])]++;
 for(let x=0;x<N;x++)if(allowed[x]&&!points.has(x)){
  const used=[],over=[];for(const q of points){const d=A.axis(x,q);used.push(d);if(++baseCount[d]>3)over.push(d);}for(const d of used)baseCount[d]--;
  if(over.length){results.push([x,['saturated-difference',over[0]]]);continue;}
  const r=propagate(x,root.points,flags,absolute,orig,glue,A,()=>false);
  if(r.terminal){results.push([x,r.terminal]);continue;}
  const signs=new Map(orig);for(const [d,t] of r.signSteps)for(const e of orbit(d,t))signs.set(e,t);
  const lits=new Set([...signs].map(([d,t])=>N*Math.min(...orbit(d,t))+t));
  const old=clauses.find(c=>c.cells.every(k=>lits.has(k)));
  if(old){results.push([x,['checked-ambient-clause',old.cells]]);continue;}
  const witness=probe(A,[...signs],1).witnesses[0];
  if(witness){results.push([x,['ambient-overflow',witness]]);continue;}
  results.push([x,null,r.points,r.signSteps.map(([e,t])=>[e,t])]);
 }
 return results;
}if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [domain,grids,total,manifest,out]=process.argv.slice(2);
 const read=p=>JSON.parse(readFileSync(p)),hash=x=>createHash('sha256').update(x).digest('hex');
 const t=Number(total);
 if(!out)throw Error('Expected DOMAIN GRID_FILE TOTAL CLAUSE_MANIFEST OUTPUT');
 const c=prepare(),l=read(domain),g=read(grids),block=g.results.find(b=>b.checked.some(r=>r.t===t&&!r.terminal));
 if(l.seed!==g.seed||!block)throw Error('Invalid signed grid branch');const trial=block.checked.find(r=>r.t===t);
 const raw=inflateSync(Buffer.from(l.zlib,'base64'));if(hash(raw)!==l.sha256)throw Error('Optional domain mismatch');
 const allowed=new Uint8Array(2187);for(const [x,,end]of JSON.parse(raw))if(!end)allowed[x]=1;for(const x of l.required)allowed[x]=1;
 const maskPath='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json';
 const absolute=inflateSync(Buffer.from(read(maskPath).bitmask_zlib_base64,'base64'));if(hash(absolute)!=='25844c402366d5525b036863500e6b0c738f8dbc83e12b1f1ae90c6715813048')throw Error('Signed cell ledger mismatch');
 const mf=read(manifest),clauses=mf.blocks.flatMap(b=>read(join(dirname(manifest),b.path)).rows);if(hash(JSON.stringify(clauses))!==mf.canonical_sha256)throw Error('Clause bank mismatch');
 const provenance={sample:323,seed:l.seed,signed_total:t,grid_direction:block.grid.direction,grid_sha256:hash(readFileSync(grids)),domain_sha256:l.sha256,bank_sha256:mf.canonical_sha256};
 const root={points:trial.points,signs:[[block.grid.direction,t],...trial.signed_steps.map(([d,t])=>[d,t])]};
 const probe=makeAmbientProbe(findAmbientObstruction,clauses.map(r=>r.witness.seed));
 const results=projectSignedGridPoints({A:c.A,initial:c.initial,absolute,allowed,glue:translatedFragmentScreen(c.fragments,c.physical),propagate:propagatePoint,clauses,probe},root);
 writeFileSync(out,JSON.stringify({provenance,required:root.points,results})+'\n');
}
