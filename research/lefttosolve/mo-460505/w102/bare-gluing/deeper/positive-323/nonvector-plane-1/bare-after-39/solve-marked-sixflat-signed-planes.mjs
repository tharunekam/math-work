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
export function signedSixFlatNode(ctx,path) {
 const {graph,absolute,original,propagate,glue,clauses,probe}=ctx,{A,base,ids,idx,rows,n}=graph,N=2187;
 const axes=(d,t)=>[d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]],long=new Set(),D=new Map(),S=new Set(base),optional=new Uint8Array(n).fill(1),global=new Uint8Array(N).fill(2);
 base.forEach(x=>global[x]=0);ids.forEach((x,i)=>{
  if(ctx.localPhysical?.[x]===2)optional[i]=0;
  else global[x]=0;
 });
 let problem=null;
 function assign(d,t){
  const es=axes(d,t);if(t===d||t===A.neg[d]||(!t&&long.has(d))||(t&&D.get(A.rep[t])===0)){problem=['opposite-long-short',d,t];return false;}
  for(const e of es){const k=e*N+t;if(D.has(e)&&D.get(e)!==t||(absolute[k>>3]>>(k&7))&1){problem=['incompatible-sign',d,t,e];return false;}}
  for(const e of es){D.set(e,t);if(t)long.add(e);}if(t)long.add(A.rep[t]);return true;
 }
 for(const [d,t] of [...original,...path])if(!assign(d,t))return {end:problem};
 let selected=[],R=[],available=[];
 for(let iter=0;iter<260;iter++){
  const prev=S.size+2*D.size+3*optional.reduce((s,v)=>s+1-v,0);
  const q=propagate(null,[...S],global,absolute,D,glue,A,()=>false);
  if(q.terminal)return {end:q.terminal,size:q.points.length};for(const [d,t] of q.signSteps)if(!assign(d,t))return {end:problem};
  for(const p of q.points)S.add(p);selected=[...S].filter(x=>idx.has(x)).map(x=>idx.get(x));
  const cl=ctx.close(graph,selected,optional,D);if(cl.end)return {end:cl.end,size:S.size};
  for(const x of cl.points)S.add(x);for(const k of cl.lits)if(!assign(Math.floor(k/N),k%N))return {end:problem};
  selected=cl.index;R=[...S];
  for(let i=0;i<n;i++)if(optional[i]&&!cl.used[i]){
   let ban=false;for(const j of selected){const r=rows[i][j];if(!r){ban=true;break;}for(const lit of r.signs){const d=Math.floor(lit/N),t=lit%N;if((t&&D.get(A.rep[t])===0)||(!t&&long.has(d))||axes(d,t).some(e=>D.has(e)&&D.get(e)!==t)){ban=true;break;}}if(ban)break;}
   if(!ban){const touch=[];for(const x of R){const d=A.axis(x,ids[i]);touch.push(d);if(++cl.freq[d]>3){ban=true;break;}}for(const d of touch)cl.freq[d]--;}
   if(ban){optional[i]=0;global[ids[i]]=2;}
  }
  const cur=S.size+2*D.size+3*optional.reduce((s,v)=>s+1-v,0);if(cur===prev)break;if(iter===259)throw Error('Monotone closure did not converge');
 }
 const inR=new Set(R);available=ids.filter((x,i)=>optional[i]&&!inR.has(x));const need=27-R.length;
 if(available.length<need)return {end:['not-enough-points',available.length,need],size:R.length};
 const field=[...R,...available],legalSet=new Set(field),adj=new Map(),freq=new Uint8Array(N);
 for(let i=1;i<R.length;i++)for(let j=0;j<i;j++){const d=A.axis(R[i],R[j]);freq[d]++;if(!adj.has(d))adj.set(d,[]);adj.get(d).push(A.plus(R[i],R[j]));}
 if(freq.some(x=>x>3))return {end:['overfull-shift'],size:R.length};
 const bad=clauses.find(c=>c.cells.every(k=>D.get(Math.floor(k/N))===k%N));if(bad)return {end:['verified-ambient-clause',bad.cells],size:R.length};
 if(D.size>original.size){const w=probe(A,[...D],1).witnesses[0];if(w)return {end:['ambient-overflow',w],size:R.length};}
 if(need<=7){
  const doubles=new Set();for(let d=0;d<N;d++)if(freq[d]===2)doubles.add(d);
  const gain=available.map(x=>new Set(R.map(p=>A.axis(x,p)).filter(d=>doubles.has(d))).size).sort((a,b)=>b-a);
  const bound=need*(need-1)/2+gain.slice(0,need).reduce((s,v)=>s+v,0);if(bound<doubles.size)return {end:['too-few-difference-repairs',bound,doubles.size],size:R.length};
 }
 const classes=[];for(const x of available){const id=idx.get(x);let k=0;while(k<classes.length&&classes[k].some(j=>rows[j][id]))k++;if(k===classes.length)classes.push([]);classes[k].push(id);if(classes.length>=need)break;}
 if(classes.length<need)return {end:['color-bound',classes.length,need],size:R.length};
 const open=[...adj].filter(([d])=>!D.has(d)).sort((a,b)=>b[1].length-a[1].length||a[0]-b[0]);let best=null;
 for(const [d,pairs] of open){
  const options=[];for(const x of field){
   const t=A.plus(pairs[0],x);if(t===d||t===A.neg[d]||(!t&&long.has(d))||(t&&D.get(A.rep[t])===0))continue;
   const newSet=new Set();let ok=true;const es=[...new Set(axes(d,t))];
   for(const e of es){const k=e*N+t;if((D.has(e)&&D.get(e)!==t)||((absolute[k>>3]>>(k&7))&1)){ok=false;break;}
    for(const sum of adj.get(e)||[]){const p=A.minus(t,sum);if(!legalSet.has(p)){ok=false;break;}if(!inR.has(p))newSet.add(p);}if(!ok)break;
   }
   if(!ok||newSet.size>need)continue;const f=[],added=[];
   for(const v of newSet){const vi=idx.get(v);if(added.some(u=>!rows[vi][idx.get(u)])){ok=false;break;}
    for(const p of [...R,...added]){const e=A.axis(v,p);f.push(e);if(++freq[e]>3){ok=false;break;}}if(!ok)break;added.push(v);}
   for(const e of f)freq[e]--;if(ok){options.push(t);if(best&&options.length>=best.options.length)break;}
  }
  if(!best||options.length<best.options.length)best={axis:d,options:options.sort((a,b)=>a-b)};if(!best.options.length)break;
 }
 if(best)return {size:R.length,available:available.length,...best};
 if(need)return {end:['proper-closed-noncollinear',R],size:R.length};
 return {end:['complete-internal-table'],points:R.slice().sort((a,b)=>a-b),signs:[...D].sort((a,b)=>a[0]-b[0]),size:R.length};
}
export function runSixTree(node,ctx,prior,budget) {
 const pending=prior?prior.map(p=>p.map(q=>q.slice())):[[]],nodes=[];
 while(pending.length&&nodes.length<budget){
  const path=pending.pop(),r=node(ctx,path);nodes.push({path,...r});
  if(r.options)for(let j=r.options.length-1;j>=0;j--)pending.push([...path,[r.axis,r.options[j]]]);
 }
 return {initial_pending:prior||[[]],nodes,pending};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [dir,previous,nodes,output]=process.argv.slice(2);if(!output)throw Error('Expected STUDY_DIRECTORY PREVIOUS_OR_DASH NODE_BUDGET OUTPUT');const r=n=>JSON.parse(readFileSync(join(dir,n))),c=prepare(),p=r('sixflat-point-domain-1.json').results.filter(row=>!row[1]),blocks=[];for(let lo=0;lo<249;lo+=8)blocks.push(r('sixflat-pairs-'+lo+'.json'));const graph=buildPairGraph(c.A,c.base,p,blocks),pr=r('sixflat-pruned-pair-graph.json');for(const wave of pr.history){for(const [x,y,points]of wave.strengthened){const i=graph.idx.get(x),j=graph.idx.get(y);graph.rows[i][j]=graph.rows[j][i]={...graph.rows[i][j],points:points.map(p=>graph.idx.get(p))};}for(const [x,y]of wave.removed){const i=graph.idx.get(x),j=graph.idx.get(y);graph.rows[i][j]=graph.rows[j][i]=null;}}if(graph.rows.flat().filter(Boolean).length!==39562)throw Error('Unexpected pair graph');const mf=r('ambient-frontier-bank-manifest.json'),clauses=mf.blocks.flatMap(b=>r(b.path).rows),h=x=>createHash('sha256').update(x).digest('hex'),mp='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json',absolute=inflateSync(Buffer.from(JSON.parse(readFileSync(mp)).bitmask_zlib_base64,'base64'));if(h(absolute)!=='25844c402366d5525b036863500e6b0c738f8dbc83e12b1f1ae90c6715813048'||h(JSON.stringify(clauses))!==mf.canonical_sha256)throw Error('Input mask or global constraints differ');const ctx={graph,absolute,original:c.initial,propagate:propagatePoint,glue:translatedFragmentScreen(c.fragments,c.physical),clauses,probe:makeAmbientProbe(findAmbientObstruction,clauses.map(r=>r.witness.seed)),close:closeSixFlatOption};const prev=previous==='-'?null:JSON.parse(readFileSync(previous));if(prev&&prev.case!=='bare-P1-in-marked-six-flat')throw Error('Wrong predecessor');const budget=Number(nodes);if(!Number.isSafeInteger(budget)||budget<1)throw Error('Positive integer budget required');const result=runSixTree(signedSixFlatNode,ctx,prev?.pending??null,budget);writeFileSync(output,JSON.stringify({case:'bare-P1-in-marked-six-flat',...result})+'\n');}
