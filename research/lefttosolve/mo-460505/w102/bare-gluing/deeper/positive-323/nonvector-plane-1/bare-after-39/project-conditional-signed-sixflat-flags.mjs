import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {readSixFlatContext} from './project-all-marked-sixflat-signed-axes.mjs';
import {applySixMask} from './resume-conditioned-sixflat-search.mjs';
import {signedSixFlatNode,runSixTree} from './solve-marked-sixflat-signed-planes.mjs';
import {prepare} from './screen-bare-p1.mjs';
import {translatedFragmentScreen} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
// Close each named plane's signed joins and propagate all membership equivalences
// through its known points. If a is inside, the other two points of each known
// line through a have identical membership. Delta IDs encode fragment*2187+point.
export function signedPhysicalProjection(c,phys,path){const {A}=c.graph,{F,fr}=phys,N=2187,D=new Map(c.original);for(const [d,t]of path)for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]]){if(D.has(e)&&D.get(e)!==t)throw Error('Conflicting input');D.set(e,t);}const signed=[...D],signedT=new Int16Array(N).fill(-1);for(const [d,t]of signed)signedT[d]=t;const newF=F.slice(),rows=[],conflicts=[],newPositive=[],newNegative=[];const parent=new Int16Array(N),tag=new Uint8Array(N),isIn=new Uint8Array(N),base=new Int16Array(N);const root=a=>{let x=a;while(parent[x]!==x){parent[x]=parent[parent[x]];x=parent[x];}return x;};for(let k=0;k<fr.length;k++){const off=k*N;isIn.fill(0);tag.fill(0);let n=0;for(let a=0;a<N;a++){parent[a]=a;if(newF[off+a]===1){base[n++]=a;isIn[a]=1;}}for(const a of fr[k][1])if(!isIn[a])throw Error('Missing positive input');let bad=null;for(let i=0;i<n&&!bad;i++)for(let j=0;j<i;j++){const a=base[i],b=base[j],t=signedT[A.axis(a,b)];if(t<0)continue;const z=A.minus(t,A.plus(a,b));if(isIn[z])continue;if(newF[off+z]===2){bad=['outside-in-forced-join',a,b,z];break;}isIn[z]=1;base[n++]=z;newF[off+z]=1;newPositive.push(off+z);if(n>27){bad=['forced-28'];break;}}if(bad){conflicts.push([k,bad]);rows.push([...base.subarray(0,n)]);continue;}
 for(let i=0;i<n;i++){const a=base[i];for(const [d,t]of signed){for(const b of [A.plus(a,d),A.minus(a,d)]){const z=A.minus(t,A.plus(a,b)),rb=root(b),rz=root(z);if(rb!==rz)parent[rz]=rb;}}}
 for(let i=0;i<N;i++){const f=newF[off+i];if(f){const p=root(i);if(tag[p]&&tag[p]!==f){bad=['inconsistent-component',i];break;}tag[p]=f;}}if(!bad)for(let i=0;i<N;i++)if(!newF[off+i]){const f=tag[root(i)];if(f===2){newF[off+i]=2;newNegative.push(off+i);}else if(f===1){throw Error('Pair closure was incomplete');}}
 if(bad)conflicts.push([k,bad]);rows.push([...base.subarray(0,n)]);}
 return {rows,flags:newF,conflicts,newPositive,newNegative};}
export function packIds(ids){const sorted=ids.slice().sort((a,b)=>a-b),b=[];let prev=-1;for(const k of sorted){let diff=k-prev;if(diff<=0)throw Error('Invalid delta');do{const byte=diff%128;diff=Math.floor(diff/128);b.push(byte+(diff?128:0));}while(diff);prev=k;}const al='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';let out='';for(let i=0;i<b.length;i+=3){const n=(b[i]<<16)|((b[i+1]||0)<<8)|(b[i+2]||0);out+=al[(n>>>18)&63]+al[(n>>>12)&63]+(i+1<b.length?al[(n>>>6)&63]:'=')+(i+2<b.length?al[n&63]:'=');}return out;}
export function gradeRoot(c,phys,h,t,makeGlue,node,pack){const enhanced={...c,localPhysical:h.flags.subarray(4374,6561),glue:makeGlue(phys.fr.map((row,k)=>[row[0],h.rows[k],row[2]]),h.flags)},record={sample:323,direction:314,total:t,physical_case:'bare original signs and D314 fixed',new_positive:h.newPositive.length,new_negative:h.newNegative.length,new_positive_delta_ids:pack(h.newPositive),new_negative_delta_ids:pack(h.newNegative),global_conflicts:h.conflicts,plane_2_new_exteriors:h.newNegative.filter(i=>i>=4374&&i<6561).map(i=>i-4374),sixflat_root:h.conflicts.length?null:node(enhanced,[[314,t]])};return {record,enhanced};}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [dir,n,out,previous,cap]=process.argv.slice(2),t=Number(n);if(!dir||!out||!Number.isInteger(t)||t<0||t>=2187)throw Error('Expected STUDY_DIR TOTAL OUTPUT [PRIOR BUDGET]');
 const c=readSixFlatContext(dir),p=prepare(),phys={F:p.physical,fr:p.fragments},mask=JSON.parse(readFileSync(join(dir,'sixflat-all-root-signed-projection.json')));
 applySixMask(c,mask.excluded_canonical_orbits);
 const q=signedPhysicalProjection(c,phys,[[314,t]]),{record,enhanced}=gradeRoot(c,phys,q,t,translatedFragmentScreen,signedSixFlatNode,packIds);
 if(!previous){writeFileSync(out,JSON.stringify(record)+'\n');}
 else {
  const old=JSON.parse(readFileSync(join(dir,previous))),budget=Number(cap);
  if(!Number.isInteger(budget)||budget<=0||old.root_total!==t||old.case!=='bare-P1-in-marked-six-flat'||!Array.isArray(old.pending)||old.pending.some(path=>path[0][0]!==314||path[0][1]!==t))throw Error('Incorrect continuation');
  if(q.conflicts.length)throw Error('Physical root already impossible');
  const next={case:old.case,root_total:t,wave:old.wave+1,physical_root:'sixflat-314-'+t+'-conditional-physical.json',...runSixTree(signedSixFlatNode,enhanced,old.pending,budget)};
  writeFileSync(out,JSON.stringify(next)+'\n');
 }
}
