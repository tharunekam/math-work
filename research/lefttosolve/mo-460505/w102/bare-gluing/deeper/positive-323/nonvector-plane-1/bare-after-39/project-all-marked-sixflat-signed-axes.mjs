import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {prepare,propagatePoint} from './screen-bare-p1.mjs';
import {translatedFragmentScreen} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
import {findAmbientObstruction} from './ambient-generation.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
import {buildPairGraph,closeSixFlatOption} from './prune-sixflat-mandatory-pair-graph.mjs';
import {signedSixFlatNode} from './solve-marked-sixflat-signed-planes.mjs';
export function readSixFlatContext(dir){const r=n=>JSON.parse(readFileSync(join(dir,n))),c=prepare(),p=r('sixflat-point-domain-1.json').results.filter(row=>!row[1]),blocks=[];for(let lo=0;lo<249;lo+=8)blocks.push(r('sixflat-pairs-'+lo+'.json'));const graph=buildPairGraph(c.A,c.base,p,blocks),pr=r('sixflat-pruned-pair-graph.json');for(const wave of pr.history){for(const [x,y,points]of wave.strengthened){const i=graph.idx.get(x),j=graph.idx.get(y);graph.rows[i][j]=graph.rows[j][i]={...graph.rows[i][j],points:points.map(p=>graph.idx.get(p))};}for(const [x,y]of wave.removed){const i=graph.idx.get(x),j=graph.idx.get(y);graph.rows[i][j]=graph.rows[j][i]=null;}}if(graph.rows.flat().filter(Boolean).length!==39562)throw Error('Unexpected pair graph');const mf=r('ambient-frontier-bank-manifest.json'),clauses=mf.blocks.flatMap(b=>r(b.path).rows),h=x=>createHash('sha256').update(x).digest('hex'),mp='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json',absolute=inflateSync(Buffer.from(JSON.parse(readFileSync(mp)).bitmask_zlib_base64,'base64'));if(h(absolute)!=='25844c402366d5525b036863500e6b0c738f8dbc83e12b1f1ae90c6715813048'||h(JSON.stringify(clauses))!==mf.canonical_sha256)throw Error('Input mask or global constraints differ');return {graph,absolute,original:c.initial,propagate:propagatePoint,glue:translatedFragmentScreen(c.fragments,c.physical),clauses,probe:makeAmbientProbe(findAmbientObstruction,clauses.map(r=>r.witness.seed)),close:closeSixFlatOption};}
export function rootSixAssignments(ctx) {
 const {graph,original,absolute}=ctx,{A,base,ids,idx,rows}=graph,N=2187,U=[...base,...ids],S=new Set(U),B=new Set(base),pairs=new Map(),long=new Set();for(const [e,t]of original)if(t){long.add(e);long.add(A.rep[t]);}
 const orbit=(d,t)=>[d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]];
 for(let i=1;i<base.length;i++)for(let j=0;j<i;j++){const d=A.axis(base[i],base[j]);if(pairs.has(d))throw Error('Mandatory base is not Sidon');pairs.set(d,A.plus(base[i],base[j]));}
 const out=[];
 for(const [d,sum] of pairs)if(!original.has(d)){
  const options=[];
  for(const y of U){const t=A.plus(sum,y),es=orbit(d,t);if(t===d||t===A.neg[d]||(!t&&long.has(d))||(t&&original.get(A.rep[t])===0))continue;
   const pts=[];let good=true;for(const e of es){const k=e*N+t;if(original.has(e)&&original.get(e)!==t||(absolute[k>>3]>>(k&7))&1){good=false;break;}if(pairs.has(e)){const u=A.minus(t,pairs.get(e));if(!S.has(u)){good=false;break;}if(!B.has(u)&&!pts.includes(u))pts.push(u);}}
   for(let i=1;i<pts.length;i++)for(let j=0;j<i;j++)if(!rows[idx.get(pts[i])][idx.get(pts[j])])good=false;
   if(good)options.push({t,orbit:N*Math.min(...es)+t,required:pts.sort((a,b)=>a-b)});
  }
  options.sort((a,b)=>a.t-b.t);out.push({d,options});
 }
 return out.sort((a,b)=>a.d-b.d);
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [dir,start,stop,out]=process.argv.slice(2);if(!out)throw Error('Expected STUDY_DIR START STOP OUTPUT');const ctx=readSixFlatContext(dir),old=JSON.parse(readFileSync(join(dir,'sixflat-first-signed-level.json'))),dom=rootSixAssignments(ctx),by=new Map();for(const r of dom)for(const o of r.options)if(!by.has(o.orbit))by.set(o.orbit,[r.d,o.t]);const reuse=new Map();for(const row of old.children){const o=dom.find(r=>r.d===314).options.find(o=>o.t===row.total);reuse.set(o.orbit,row);}const keys=[...by].sort((a,b)=>a[0]-b[0]);const hi=Number(stop),lo=Number(start);if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo<0||hi>keys.length||lo>=hi)throw Error('Invalid signed-root range');const tests=[];for(const [code,[d,t]] of keys.slice(lo,hi)){const q=reuse.get(code)||signedSixFlatNode(ctx,[[d,t]]);tests.push({code,d,t,size:q.size??null,end:q.end??null,next_axis:q.axis??null,options:q.options??[]});}writeFileSync(out,JSON.stringify({lo,hi,unique_signed_orbits:keys.length,tests})+'\n');}
