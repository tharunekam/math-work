import {readFileSync,writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';
import {prepare,propagatePoint} from './screen-bare-p1.mjs';
import {translatedFragmentScreen} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
export function refineAperiodicTail(A,initial,abs,allowed,R,g,trial,glue,propagate,returnCandidates=false){
 const {plus,minus,neg,rep,axis}=A,N=2187,S=new Set(R),capacity=27-R.length;
 if(capacity<1||capacity>5)throw Error('finite tail supports one to five added points');
 const D=new Map(initial);for(const d of [g.direction,rep[plus(g.direction,trial.t)],rep[minus(g.direction,trial.t)]])D.set(d,trial.t);
 for(const [d,t] of trial.signed_steps)for(const e of [d,rep[plus(d,t)],rep[minus(d,t)]])D.set(e,t);
 const freq=new Uint8Array(N);for(let i=1;i<R.length;i++)for(let j=0;j<i;j++)freq[axis(R[i],R[j])]++;
 const double=[];for(let d=1;d<N;d++){if(freq[d]>3)throw Error('nonaperiodic root survived');if(freq[d]===2)double.push(d);}
 const flags=Uint8Array.from(allowed,v=>v?0:2),records=[],candidates=[];
 for(let x=0;x<N;x++)if(allowed[x]&&!S.has(x)){
   const ds=R.map(y=>axis(x,y)),n0=new Map();let bad=null;for(const d of ds){const n=(n0.get(d)||freq[d])+1;n0.set(d,n);if(n>3){bad=['saturated-difference',d];break;}}
   if(bad){records.push([x,bad]);continue;}
   const q=propagate(x,R,flags,abs,D,glue,A,()=>false);
   if(q.terminal){records.push([x,q.terminal]);continue;}
   const need=q.points.filter(p=>!S.has(p)).sort((a,b)=>a-b);
   records.push([x,null,need]);candidates.push({x,ds,need,fix:double.filter(d=>ds.includes(d))});
 }
 const possible=new Set(candidates.map(c=>c.x)),active=candidates.filter(c=>c.need.every(x=>possible.has(x)));
 const fix=active.map(c=>c.fix.length).sort((a,b)=>b-a).slice(0,capacity).reduce((a,b)=>a+b,0)+capacity*(capacity-1)/2;
 if(returnCandidates)return {mandatory:R,individual_records:records,active:active.map(c=>c.x),double,fix};
 let checked=0;const survivors=[];const picked=[],curr=freq.slice();
 function descend(start){
   const left=capacity-picked.length;
   if(left===0){
     checked++;const I=new Set(picked.map(i=>active[i].x));if(picked.some(i=>active[i].need.some(p=>!I.has(p))))return;
     if(curr.some(c=>c===2))return;survivors.push([...I]);return;
   }
   for(let i=start;i<=active.length-left;i++){
     const x=active[i],ds=[...x.ds,...picked.map(j=>axis(active[j].x,x.x))];let good=true;
     for(const d of ds)if(++curr[d]>3)good=false;
     if(good){picked.push(i);descend(i+1);picked.pop();}
     for(const d of ds)curr[d]--;
   }
 }
 if(fix>=double.length)descend(0);
 return {seed:g.direction,t:trial.t,mandatory:R,tail_size:capacity,double_differences:double,individual_records:records,
   viable_after_individual:active.length,maximum_repair_pairs:fix,visited_full_tails:checked,remaining_27_sets:survivors};
}
export function completeDifferenceTail(A,R,budget=10000000,eligible=null){
 const {axis}=A,N=2187,base=new Uint8Array(N),S=new Set(R),k=27-R.length;
 if(k<1||k>6)throw Error('Expected a tail of size one to six');
 for(let i=1;i<R.length;i++)for(let j=0;j<i;j++)base[axis(R[i],R[j])]++;
 const need=[];for(let d=1;d<N;d++){if(base[d]>3)return {status:'EXCLUDED',overfull:d};if(base[d]===2)need.push(d);}
 const critical=new Set(need),cand=[];
 for(let x=0;x<N;x++)if(!S.has(x)&&(!eligible||eligible[x])){
   const ds=R.map(s=>axis(s,x)),m=new Map(),hits=new Set();let possible=true;
   for(const d of ds){const v=1+(m.get(d)||0);m.set(d,v);if(base[d]+v>3){possible=false;break;}if(critical.has(d))hits.add(d);}
   if(possible)cand.push({x,ds,hits:[...hits]});
 }
 cand.sort((a,b)=>b.hits.length-a.hits.length||a.x-b.x);
 const maxBetween=k*(k-1)/2,rawMax=maxBetween+cand.slice(0,k).reduce((n,r)=>n+r.hits.length,0),freq=base.slice(),fixed=[],covered=new Uint8Array(N),survivors=[];let visited=0,tested=0,stopped=false;
 function dfs(at,coveredCount){
   if(stopped)return;const left=k-fixed.length;
   if(!left){
     tested++;if(freq.some(n=>n===2))return;survivors.push(fixed.map(i=>cand[i].x));return;
   }
   for(let i=at;i<=cand.length-left;i++){
     const row=cand[i];if(coveredCount+left*row.hits.length+maxBetween<need.length)break;
     if(++visited>budget){stopped=true;return;}
     const ds=[...row.ds,...fixed.map(j=>axis(row.x,cand[j].x))];let ok=true;
     for(const d of ds)if(++freq[d]>3)ok=false;
     let more=0;for(const d of row.hits)if(!covered[d]++)more++;
     if(ok){fixed.push(i);dfs(i+1,coveredCount+more);fixed.pop();}
     for(const d of row.hits)covered[d]--;for(const d of ds)freq[d]--;
     if(stopped)return;
   }
 }
 if(rawMax>=need.length)dfs(0,0);
 return {status:stopped?'BUDGET':survivors.length?'OPEN':'EXCLUDED',mandatory:[...R],tail:k,required_double_directions:need,available_individuals:cand.length,
   maximum_pair_repairs:rawMax,individual_gain_histogram:cand.reduce((a,r)=>(a[r.hits.length]=(a[r.hits.length]||0)+1,a),{}),tested_states:visited,full_tail_states:tested,
   surviving_point_sets:survivors};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [grids,source,t,limit,out]=process.argv.slice(2),read=p=>JSON.parse(readFileSync(p)),c=prepare(),g=read(grids).results[0],l=read(source),tri=g.checked.find(x=>x.t===Number(t)),n=Number(limit);
 if(!out||!tri||tri.terminal||!Number.isSafeInteger(n)||n<1)throw Error('Expected GRIDS POINT_DOMAIN SIGNED_SUM BUDGET OUTPUT');
 const allowed=new Uint8Array(2187);for(const [p,_,reason] of JSON.parse(inflateSync(Buffer.from(l.zlib,'base64'))))if(!reason)allowed[p]=1;for(const p of l.required)allowed[p]=1;
 const abs=inflateSync(Buffer.from(read('research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json').bitmask_zlib_base64,'base64'));
 const r=refineAperiodicTail(c.A,c.initial,abs,allowed,tri.points,g.grid,tri,translatedFragmentScreen(c.fragments,c.physical),propagatePoint,true),flt=new Uint8Array(2187);for(const p of r.active)flt[p]=1;
 const z=completeDifferenceTail(c.A,tri.points,n,flt);writeFileSync(out,JSON.stringify({specimen:323,seed:l.seed,t:tri.t,eligibility:r,enumeration:z})+'\n');
}
