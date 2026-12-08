import {enumerateDoubles} from './eight-double-second-differences.mjs';
import {cyclicScreen} from './shared-cyclic-order.mjs';
import {examineAll} from './rich-small-palettes.mjs';
import {solveCandidates} from './lifted-diameter-segments.mjs';
import {cohort,refinedTest} from './nineteen-digit-ten-lifts.mjs';
import {twoFullLines,gridRotations} from './translated-pentagons.mjs';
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
function certifyPinned(size,allowed,pins){const good=new Set(allowed);
 const V=Array.from({length:25},(_,i)=>i),full=(1<<25)-1,b=i=>1<<i;
 const add=(a,d)=>((a%5+d%5)%5)+5*(((a/5|0)+(d/5|0))%5);
 const minus=d=>(5-d%5)%5+5*((5-(d/5|0))%5), norm=d=>((d%5)**2+2*(d/5|0)**2)%5;
 const goodDirs=V.filter(a=>good.has(a)),dirs=goodDirs.filter(a=>a<minus(a)).map(a=>{
  const a2=add(a,a), L=new Set([0,a,a2,minus(a),minus(a2)]),g=V.map(x=>V.reduce((m,y)=>{const d=add(y,minus(x));return !L.has(d)&&good.has(d)?m|b(y):m;},0));
  const lines=[...new Set(V.map(x=>[...L].reduce((m,l)=>m|b(add(x,l)),0)))];
  return {a,a2,good2:good.has(a2),g,lines,f:V.map(x=>b(add(x,a))),s:V.map(x=>b(add(x,a2)))};
 });const out={size,allowed,count:0,covered:0,fail:0,witness:null};
 function component(S,g,x){let v=b(x),old=0;while(v!==old){old=v;for(let t=v;t;t&=t-1)v|=S&g[31-Math.clz32(t&-t)];}return v;}
 function check(U){out.count++;const S=full^U;
 for(const {a,a2,good2,g,lines,f,s} of dirs){
 let X=0,Y=0;for(let i=S;i;i&=i-1){const bit=i&-i,x=31-Math.clz32(bit);if(S&f[x])X|=bit;if(S&s[x])Y|=bit;}
 for(const l of lines)if((S&l)===l){const pt=31-Math.clz32(l&-l);if((component(X,g,pt)&l)===l){out.covered++;return;}}
 if(good2&&X&&Y&&component(X,g,31-Math.clz32(X&-X))===X&&component(Y,g,31-Math.clz32(Y&-Y))===Y){out.covered++;return;}
 }out.fail++;(out.left??=[]).push(V.filter(x=>U&b(x)));}
 const holes=25-size;
 function visit(z,k,m){if(k===holes){check(m);return;}for(let i=z;i<=25-(holes-k);i++)visit(i+1,k+1,m|b(i));}visit(pins,0,0);return out;
}
function pinnedMasks(B){
 const result=new Map(),slopes=[];
 for(let u=0;u<5;u++)for(let v=0;v<5;v++)if(u||v){
  const V=Array.from({length:24},(_,i)=>i+1),code=V.map(a=>{const x=a%5,y=a/5|0;return (x*x+2*y*y)%5+5*((2*x*y*u+4*y*y*v)%5);});
  const banks=[1,2,3,4].map(h=>[...new Set(code.filter(k=>k%5===h))]);
  if(banks.some(L=>L.length<2))throw Error('singleton norm under a nonzero affine change');
  if(banks.some((L,i)=>L.length>B[i+1])||banks[0].length!==2||banks[3].length!==2)continue;slopes.push([u,v]);
  const opt=banks.map((L,i)=>{const need=Math.max(0,2*L.length-B[i+1]),q=[];for(let m=0;m<1<<L.length;m++){const s=L.filter((_,j)=>m&(1<<j));if(s.length===need&&(!(i===0||i===3)||s.every(x=>x>4)))q.push(s);}return q;});
  for(const a of opt[0])for(const b of opt[1])for(const c of opt[2])for(const d of opt[3]){
   const usable=new Set([...a,...b,...c,...d]),D=V.filter((_,i)=>usable.has(code[i])),key=D.join();if(!result.has(key))result.set(key,{D,examples:0});result.get(key).examples++;
  }
 }return {slopes,masks:[...result.values()]};
}
const menus=examineAll(cyclicScreen([4,5].map(t=>enumerateDoubles(0,t))),26,12,false,true);
const rows=menus.flatMap(r=>r.examples),earlyCases=new Map();
for(const [index,row] of rows.entries()){
 const E=cap(row),h=norms[row.T[0]][row.T[1]],B=[0,...[1,2,3,4].map(i=>E[i*h%5])],key=B.join();
 const size=26-row.T.length;if(!earlyCases.has(key))earlyCases.set(key,{B,size,indices:[]});
 const r=earlyCases.get(key);r.size=Math.min(r.size,size);r.indices.push(index);
}
const early=[];
for(const {B,size,indices} of earlyCases.values())for(const mode of ['ring','tangent']){
 const r=cohort(B,size,mode);let refined=null;
 if(r.feasible.length){
  if(B.join()!=='0,2,3,3,2')throw Error('unexpected early budget');
  const v=refinedTest(r,[0,3,3,3,3]);if(v.remain.length)throw Error('unresolved early refinement');
  refined=v.stats;
 }
 early.push({B,size,indices,mode,broad:r.broad,feasible:r.feasible.length,refined});
}
const {slopes,masks}=pinnedMasks([0,3,3,3,3]),graphs=[];
for(const [size,pins] of [[22,4],[21,5]])for(const {D} of masks){
 const z=certifyPinned(size,D,pins),holes=z.left||[];let doubleLine=0,grid=0;
 for(const U of holes){const S=new Set(V.filter(x=>!U.includes(x)));
  if(twoFullLines(S,D))doubleLine++;
  else if(gridRotations(S,D))grid++;
  else throw Error('unresolved affine residue support');
 }
 graphs.push({size,pins,D,complements:z.count,increment:z.covered,doubleLine,grid});
}
const oldScale=[];
for(const [index,row] of rows.entries())for(const mode of ['ring','tangent'])for(const scale of [1,2]){
 const passed=[],r=solveCandidates(mode,row,scale,26,{onPalette:p=>passed.push(p)});
 let refined=null;
 if(passed.length){
  const uniqueNorms=[1,2,3,4].filter(h=>passed.every(p=>p.filter(v=>v%5===h).join()===passed[0].filter(v=>v%5===h).join()));
  const z=solveCandidates(mode,row,scale,26,{valid:new Set(passed.map(p=>p.join())),uniqueNorms});
  if(z.survive)throw Error('unresolved old-scale configuration');refined={uniqueNorms,branches:z.branches,cliqueNodes:z.cliqueNodes};
 }
 oldScale.push({index,mode,scale,menus:r.menus,eligible:r.eligible,branches:r.branches,cliqueNodes:r.cliqueNodes,passed,refined});
}
if(rows.length!==68||oldScale.length!==272||graphs.length!==24)throw Error('missing cases');
console.log(JSON.stringify({menus,early,slopes,graphs,oldScale},null,2));
