import {enumerateDoubles} from './eight-double-second-differences.mjs';
import {cyclicScreen} from './shared-cyclic-order.mjs';
import {examineAll} from './rich-small-palettes.mjs';
import {build} from './seventeen-digit-lifts.mjs';
import {cohort} from './nineteen-digit-ten-lifts.mjs';
import {solveCandidates} from './lifted-diameter-segments.mjs';
// Test doubled digit supports against compatible first and mixed physical differences.
const q=5, mod=x=>(x%5+5)%5, V=Array.from({length:25},(_,i)=>i);
const pack=(x,y)=>mod(x)+5*mod(y), sub=(a,b)=>pack(a%5-b%5,(a/5|0)-(b/5|0));
const mul=(a,b)=>pack((a%5)*(b%5)-2*(a/5|0)*(b/5|0),(a%5)*(b/5|0)+(b%5)*(a/5|0));
const cj=a=>pack(a%5,-(a/5|0)), dot=(a,b)=>mod((a%5)*(b%5)+2*(a/5|0)*(b/5|0));
const H=V.filter(i=>dot(i,i)===1), b=i=>2**i;
const orientationSets=[1,5].map(scale=>H.map(x=>mul(x,scale)).filter(x=>x<sub(0,x)));
const norms=V.map(i=>V.map(j=>dot(sub(i,j),sub(i,j))));
const adj=V.map(i=>V.reduce((a,j)=>a+(norms[i][j]===1?b(j):0),0));
const transforms=H.flatMap(h=>[V.map(x=>mul(h,x)),V.map(x=>mul(h,cj(x)))]);
const pop=v=>{v-=(v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);return ((v+(v>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};

function cap(row){const {T,A,B}=row,R=B.slice();for(let i=0;i<T.length;i++)for(let j=0;j<i;j++){
 const d=sub(T[j],T[i]),h=norms[T[i]][T[j]],p=dot(d,A[i]),q=dot(d,A[j]);
 const k=Math.max(2,new Set([0,p,q,mod(p+q)]).size);R[h]=Math.min(R[h],B[h]-k+1);
 }return R;}
const groups=cyclicScreen([4,5].map(t=>enumerateDoubles(0,t)));
const menus=examineAll(groups,24,11,false,true),cases=menus.flatMap(z=>z.examples),early=[],oldScale=[];
const collapsed=new Map();
for(const row of cases){
 const R=cap(row);early.push(R);
 if(R.slice(1).every(n=>n<=2)&&R.slice(1).some(n=>n===1))continue;
 if(row.T[0]!==0||row.T[1]!==1)throw Error('unnormalized early portfolio');
 const key=R.join();if(collapsed.has(key))continue;
 const runs=['ring','tangent'].map(mode=>cohort(R,19,mode));if(runs.some(r=>r.feasible.length))throw Error('broad early lift');
 collapsed.set(key,runs.map(r=>({B:r.budget,mode:r.mode,broad:r.broad})));
}
for(const [i,row] of cases.entries())for(const mode of ['ring','tangent'])for(const scale of [1,2]){
 const r=solveCandidates(mode,row,scale,24);if(r.survive)throw Error('old-scale survivor');oldScale.push({index:i,...r});
}
if(cases.length!==20||oldScale.length!==80)throw Error('unmatched case count');
console.log(JSON.stringify({menus,early,earlyLifts:[...collapsed.values()],oldScale},null,2));
