import {readFileSync,writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {dirname,join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {prepare,propagatePoint} from './screen-bare-p1.mjs';
import {translatedFragmentScreen} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
import {findAmbientObstruction} from './ambient-generation.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
export function sixFlatPairs(A,base,peers,initial,absolute,glue,propagate,probe,clauses,lo,hi) {
 const N=2187,opts=peers.map(r=>r[0]),allow=new Uint8Array(N).fill(2),rec=[],baseSet=new Set(base);
 for(const x of [...base,...opts])allow[x]=0;
 const orbits=(d,t)=>[d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]];
 function install(D,d,t){for(const q of orbits(d,t)){if(D.has(q)&&D.get(q)!==t)return false;}for(const q of orbits(d,t))D.set(q,t);return true;}
 const cached=new Map(),original=new Map(initial);
 for(let i=lo;i<hi&&i<peers.length;i++)for(let j=i+1;j<peers.length;j++){
  const [x,,rx,sx]=peers[i],[y,,ry,sy]=peers[j],D=new Map(original);let bad=null;
  for(const [d,t]of [...sx,...sy])if(!install(D,d,t)){bad=['opposite-signed-singletons',d,t];break;}
  if(bad){rec.push([x,y,bad]);continue;}
  const R=[...new Set([...rx,...ry])],q=propagate(null,R,allow,absolute,D,glue,A,()=>false);
  if(q.terminal){rec.push([x,y,q.terminal]);continue;}
  for(const [d,t]of q.signSteps)if(!install(D,d,t))throw Error('Inconsistent checked propagator');
  const fresh=[...D].filter(([d,t])=>!original.has(d)).map(([d,t])=>2187*Math.min(...orbits(d,t))+t),key=[...new Set(fresh)].sort((a,b)=>a-b).join(',');
  if(key){if(cached.has(key))bad=cached.get(key);else{
   const lits=new Set([...D].map(([d,t])=>2187*Math.min(...orbits(d,t))+t));
   const old=clauses.find(c=>c.cells.every(t=>lits.has(t)));
   if(old)bad=['previous-clause',old.cells];else{const w=probe(A,[...D],1).witnesses[0];if(w)bad=['ambient-overflow',w];}cached.set(key,bad);
  }}
  if(bad){rec.push([x,y,bad]);continue;}
  rec.push([x,y,null,q.points.filter(p=>p!==x&&p!==y&&!baseSet.has(p)),[...new Set(fresh)].sort((a,b)=>a-b)]);
 }
 return {lo,hi,optional:opts.length,pairs:rec};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [ledger,bank,start,stop,out]=process.argv.slice(2);if(!out)throw Error('Expected SIX_FLAT_FIXED_POINT_LEDGER CLAUSE_MANIFEST START STOP OUTPUT');const read=p=>JSON.parse(readFileSync(p)),c=prepare(),q=read(ledger),mf=read(bank),rows=mf.blocks.flatMap(b=>read(join(dirname(bank),b.path)).rows),hash=x=>createHash('sha256').update(x).digest('hex');if(hash(JSON.stringify(rows))!==mf.canonical_sha256)throw Error('Star clause bank mismatch');const a='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json',mask=inflateSync(Buffer.from(read(a).bitmask_zlib_base64,'base64'));if(hash(mask)!=='25844c402366d5525b036863500e6b0c738f8dbc83e12b1f1ae90c6715813048')throw Error('Signed mask mismatch');const peers=q.results.filter(r=>!r[1]);if(peers.length!==250||q.conditional_implications.feasible.join()!==peers.map(r=>r[0]).join())throw Error('Wrong six-flat optional membership roster');const result=sixFlatPairs(c.A,q.required,peers,c.initial,mask,translatedFragmentScreen(c.fragments,c.physical),propagatePoint,makeAmbientProbe(findAmbientObstruction,rows.map(r=>r.witness.seed)),rows,Number(start),Number(stop));writeFileSync(out,JSON.stringify(result)+'\n');}
