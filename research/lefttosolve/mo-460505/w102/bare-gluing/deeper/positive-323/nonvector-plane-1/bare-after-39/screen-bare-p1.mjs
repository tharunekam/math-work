import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync,deflateSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';
import {coordinates,originalSigns} from '../conditional-39/native-host-check/marked-635162/project-eight-bare-exteriors.mjs';
import {translatedFragmentScreen} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
const study='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323';
const read=p=>JSON.parse(readFileSync(p));
const hash=b=>createHash('sha256').update(b).digest('hex');
export function propagatePoint(optional,mandatory,flags,absolute,initial,glue,A,permitPeriod=null) {
  const N=2187, allowed=new Uint8Array(N),inside=new Uint8Array(N),state=new Int16Array(N).fill(-1),long=new Uint8Array(N);
  for(let i=0;i<N;i++)allowed[i]=flags[i]!==2;
  for(const [d,t] of initial){state[d]=t;if(t){long[d]=1;long[A.rep[t]]=1;}}
  const points=[],steps=[],signSteps=[];
  let end=null;
  function add(x,why){
   if(end||inside[x])return;
   if(!allowed[x]){end=['outside',x,why];return;}
   inside[x]=1;points.push(x);steps.push([x,why]);if(points.length>27)end=['capacity',x];
  }
  function legal(d,t){
   if(t===d||t===A.neg[d]||t&&state[A.rep[t]]===0||!t&&long[d])return false;
   for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]]){
    const k=N*e+t;if(state[e]>=0&&state[e]!==t||absolute[k>>3]>>(k&7)&1)return false;
   }return true;
  }
  function sign(d,t,why){
   if(!legal(d,t)){end=['incompatible',d,t,why];return false;}
   let fresh=false;
   for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])if(state[e]<0){state[e]=t;fresh=true;if(t)long[e]=1;}
   if(t)long[A.rep[t]]=1;
   if(fresh)signSteps.push([d,t,why]);
   return fresh;
  }
  for(const x of mandatory)add(x,['base']);if(optional!==null)add(optional,['hypothesis']);
  const period=new Set();
  let again=true;
  while(again&&!end){
   again=false;const old=points.length;
   for(let i=1;i<points.length&&!end;i++)for(let j=0;j<i&&!end;j++){
    const a=points[i],b=points[j],d=A.axis(a,b),t=state[d];
    if(t>=0)add(A.minus(t,A.plus(a,b)),['line',a,b,d,t]);
   }
   if(end)break;
   const overlaps=new Map();
   for(let i=1;i<points.length&&!end;i++)for(let j=0;j<i&&!end;j++){
    const a=points[i],b=points[j],diff=A.minus(a,b),d=A.rep[diff];
    if(inside[A.neg[A.plus(a,b)]]&&state[d]<0)again=sign(d,0,['affine-triple',a,b])||again;
    if(!overlaps.has(d))overlaps.set(d,[]);overlaps.get(d).push(diff===d?a:b);
   }
   for(const [d,top]of overlaps){
    if(end||top.length<3)continue;
    const [x,y,z]=top,e=A.axis(x,y),t=A.plus(x,A.plus(y,z)),line=top.length===3&&legal(e,t);
    let periodic=(!permitPeriod||permitPeriod(d,points))&&legal(d,0)&&(!period.size||period.has(d));
    const ext=new Set(points);
    if(periodic){for(const p of points){ext.add(A.plus(p,d));ext.add(A.minus(p,d));}periodic=ext.size<=27&&[...ext].every(p=>allowed[p]);}
    if(!line&&!periodic){end=['distinct-translates',d,top];break;}
    if(!line){
     period.add(d);again=sign(d,0,['period',top])||again;for(const p of ext)add(p,['period',d,top]);
    }else if(!periodic)again=sign(e,t,['translated-line',d,top])||again;
   }
   if(end)break;
   const f=glue({points,inside,allowed,axis:A.axis,plus:A.plus,minus:A.minus,legal});
   if(f.terminal){end=f.terminal;break;}
   for(const p of f.mandatory)add(p,['mandatory-fragment']);
   for(const [d,[t]] of f.restrictions){if(end)break;again=sign(d,t,['distinct-fragment-line'])||again;}
   if(points.length>old)again=true;
  }
  return {optional,terminal:end,points,steps,signSteps};
}

export function prepare() {
 const physical=Buffer.alloc(3481*2187);
 for(const i of [0,1150,2300,3450]){
  const r=read(study+'/short-domain/bare-physical-flags-'+i+'.json'),block=inflateSync(Buffer.from(r.flags_zlib_base64,'base64'));
  if(r.plane_start!==i||block.length!==r.planes*2187||hash(block)!==r.sha256)throw Error('Wrong physical range');
  block.copy(physical,i*2187);
 }
 const overlay=read(study+'/nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json');
 if(hash(physical)!==overlay.baseline_sha256)throw Error('Wrong baseline');
 for(const k of overlay.new_exterior_indices){if(physical[k])throw Error('Overlapping overlay');physical[k]=2;}
 if(hash(physical)!=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea')throw Error('Wrong updated flags');
 const sr=read(study+'/global-vector-hosts/absolute-signed-635426.json'),absolute=inflateSync(Buffer.from(sr.bitmask_zlib_base64,'base64'));
 if(hash(absolute)!=='dbe7e90e873542e4f07add467aac8c8f439d305d720857f2192acfd3ff78e47e')throw Error('Wrong signed mask');
 const fr=read(study+'/short-domain/nonvector-fragments.json'),raw=inflateSync(Buffer.from(fr.data,'base64'));
 if(hash(raw)!=='ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad')throw Error('Wrong fragment bank');
 const fragments=JSON.parse(raw),A=coordinates();
 const initial=originalSigns(read(study+'/nonvector-plane-1/conditional-39/signed-input-39.json').catalogue,A);
 const glue=translatedFragmentScreen(fragments,physical),row=physical.subarray(2*2187,3*2187);
 const run=(x,points)=>propagatePoint(x,points,row,absolute,initial,glue,A);
 return {run,row,base:fragments[2][1],A,initial,absolute,fragments,physical};
}
export function rankPoints(ctx) {
 const hist={},classes=new Map(),terminals=[];
 for(let x=0;x<2187;x++)if(ctx.row[x]===0){
  const r=ctx.run(x,ctx.base),label=r.terminal?.[0]||r.points.length;hist[label]=(hist[label]||0)+1;
  if(r.terminal){terminals.push([x,r.terminal]);continue;}
  const points=r.points.slice().sort((a,b)=>a-b),key=points.join();
  if(!classes.has(key))classes.set(key,{points,seeds:[],marked_seeds:[]});
  const c=classes.get(key);c.seeds.push(x);c.marked_seeds.push(ctx.A.plus(x,1541));
 }
 const max=Math.max(...[...classes.values()].map(c=>c.points.length));
 return {specimen:323,fragment:2,earlier_marked_plane:1,marked_translation:1541,histogram:hist,terminal_hypotheses:terminals,
  maximum_forced_size:max,maximum_classes:[...classes.values()].filter(c=>c.points.length===max),ambient_solution:false};
}
export function conditionalScan(ctx,group) {
 const required=group.points,seed=group.seeds[0];
 const rows=[],count={};
 for(let x=0;x<2187;x++)if(ctx.row[x]===0&&!required.includes(x)){
  const r=ctx.run(x,required),k=r.terminal?.[0]||'unclassified';count[k]=(count[k]||0)+1;
  rows.push([x,r.points,r.terminal]);
 }
 const raw=Buffer.from(JSON.stringify(rows));
 return {sample:323,plane:1,canonical_fragment:2,seed,required,seeds:group.seeds,count,raw_size:raw.length,
  sha256:hash(raw),zlib:deflateSync(raw,{level:9}).toString('base64')};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [mode,seed,path]=process.argv.slice(2),ctx=prepare();
 if(mode==='rank'&&seed&&!path)writeFileSync(seed,JSON.stringify(rankPoints(ctx),null,2)+'\n');
 else if(mode==='scan'&&seed&&path){
  const manifest=read(study+'/nonvector-plane-1/bare-after-39/six-maximal-hulls.json');
  const group=manifest.maximum_classes.find(c=>c.seeds[0]===Number(seed));
  if(!group)throw Error('Unknown conditional hull');
  writeFileSync(path,JSON.stringify(conditionalScan(ctx,group))+'\n');
 }else throw Error('Expected rank OUTPUT or scan CANONICAL_SEED OUTPUT');
}
