import {pathToFileURL} from 'node:url';
import {cohort,refinedTest} from './nineteen-digit-ten-lifts.mjs';
import {build} from './seventeen-digit-lifts.mjs';
function certifyDirections(size,allowed){const good=new Set(allowed);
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
 function visit(z,k,m){if(k===holes){check(m);return;}for(let i=z;i<=25-(holes-k);i++)visit(i+1,k+1,m|b(i));}visit(1,1,1);return out;
}
function affineDirectionMasks(B){
 const result=new Map(),slopes=[];
 for(let u=0;u<5;u++)for(let v=0;v<5;v++)if(u||v){
  const V=Array.from({length:24},(_,i)=>i+1),code=V.map(a=>{const x=a%5,y=a/5|0;return (x*x+2*y*y)%5+5*((2*x*y*u+4*y*y*v)%5);});
  const banks=[1,2,3,4].map(h=>[...new Set(code.filter(k=>k%5===h))]);
  if(banks.some(L=>L.length<2))throw Error('singleton norm under a nonzero affine change');
  if(banks.some((L,i)=>L.length>B[i+1]))continue;slopes.push([u,v]);
  const opt=banks.map((L,i)=>{const need=Math.max(0,2*L.length-B[i+1]),q=[];for(let m=0;m<1<<L.length;m++){const s=L.filter((_,j)=>m&(1<<j));if(s.length===need)q.push(s);}return q;});
  for(const a of opt[0])for(const b of opt[1])for(const c of opt[2])for(const d of opt[3]){
   const usable=new Set([...a,...b,...c,...d]),D=V.filter((_,i)=>usable.has(code[i])),key=D.join();if(!result.has(key))result.set(key,{D,examples:0});result.get(key).examples++;
  }
 }return {slopes,masks:[...result.values()]};
}
function liftAndDirections(B,size){
 const lifts=[];for(const mode of ['ring','tangent']){
  const r=cohort(B,size,mode),v=refinedTest(r);if(v.remain.length)throw Error('unexcluded lifts');
  const table=build(mode);for(const {palette,W} of r.feasible){if(W.length!==size)throw Error('invalid broad sample length');
   for(let i=0;i<W.length;i++)for(let j=0;j<i;j++)if(!palette.includes(table[W[i]][W[j]]))throw Error('bad broad sample edge');}
  lifts.push({mode,broad:r.broad,feasible:r.feasible.length,positive:r.feasible[0],refined:v.stats});
 }
 const {slopes,masks}=affineDirectionMasks(B),graphs=masks.map(({D,examples})=>({examples,...certifyDirections(size,D)}));
 if(graphs.some(g=>g.fail))throw Error('unresolved affine mask');return {B,size,lifts,slopes,graphs};
}
export {certifyDirections,affineDirectionMasks};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 console.log(JSON.stringify(liftAndDirections([0,2,3,3,3],21),null,2));
}
