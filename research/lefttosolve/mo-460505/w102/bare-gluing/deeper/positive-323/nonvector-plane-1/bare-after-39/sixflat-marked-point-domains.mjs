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
}export function closePointImplications(ledger,external=[]) {
 const inside=new Set(ledger.required),rows=new Map(ledger.results.map(r=>[r[0],r]));
 const rejected=new Map();for(const [x,b]of ledger.results)if(b)rejected.set(x,['original-rejection',b[0]]);for(const x of external)rejected.set(x,['verified-tail']);
 const levels=[];let wave;
 do{wave=[];for(const [x,b,points] of ledger.results)if(!b&&!rejected.has(x)){
   const y=points.find(y=>!inside.has(y)&&(!rows.has(y)||rejected.has(y)));if(y!==undefined)wave.push([x,y]);
  }for(const [x,y]of wave)rejected.set(x,['implies-impossible-point',y]);if(wave.length)levels.push(wave);
 }while(wave.length);
 return {levels,feasible:ledger.results.filter(([x,b])=>!b&&!rejected.has(x)).map(r=>r[0])};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [bank,out]=process.argv.slice(2);if(!out)throw Error('Expected CLAUSE_MANIFEST OUTPUT_PREFIX');const read=p=>JSON.parse(readFileSync(p)),hash=x=>createHash('sha256').update(x).digest('hex'),c=prepare(),A=c.A,basis=[11,243,322,416,892,901],H=new Set([0]);for(const b of basis)for(const x of [...H]){H.add(A.plus(x,b));H.add(A.minus(x,b));}if(H.size!==729)throw Error('Wrong marked six-flat');const allowed=Uint8Array.from({length:2187},(_,x)=>H.has(x)&&c.row[x]!==2?1:0),mf=read(bank),clauses=mf.blocks.flatMap(b=>read(join(dirname(bank),b.path)).rows),src='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json',absolute=inflateSync(Buffer.from(read(src).bitmask_zlib_base64,'base64'));if(hash(JSON.stringify(clauses))!==mf.canonical_sha256||hash(absolute)!=='25844c402366d5525b036863500e6b0c738f8dbc83e12b1f1ae90c6715813048')throw Error('Bad finite input');
const root={points:c.base,signs:[]},ctx={A,initial:c.initial,absolute,allowed,glue:translatedFragmentScreen(c.fragments,c.physical),propagate:propagatePoint,clauses,probe:makeAmbientProbe(findAmbientObstruction,clauses.map(r=>r.witness.seed))};for(let wave=0;;wave++){const results=projectSignedGridPoints(ctx,root),data={sample:323,hypothesis:'marked P1 is contained in the rank-six span of its nine required points',basis,required:c.base,wave,results};data.conditional_implications=closePointImplications(data);const before=allowed.reduce((a,b)=>a+b,0)-c.base.length;writeFileSync(out+'-'+wave+'.json',JSON.stringify(data)+'\n');if(data.conditional_implications.feasible.length===before)break;allowed.fill(0);for(const x of [...c.base,...data.conditional_implications.feasible])allowed[x]=1;}}
