import {pathToFileURL} from 'node:url';
import {build,search} from './seventeen-digit-lifts.mjs';
import {geomExact} from './exact-planar-rigidity.mjs';
function cohort(budget,sz,mode) {
 const table=build(mode),opt=[[]],broad={palettes:0,nodes:0},feasible=[];
 for(let h=1;h<=4;h++){const plans=[];
  for(let m=1;m<32;m++){const P=[0,1,2,3,4].filter(i=>m&(1<<i)).map(i=>h+5*i);
   if(P.length===budget[h]&&(h!==1||P.includes(1)))plans.push(P);}
  opt[h]=plans;
 }
 for(const a of opt[1])for(const b of opt[2])for(const c of opt[3])for(const d of opt[4]){
   const palette=[...a,...b,...c,...d];broad.palettes++;
   const W=search(table,mode,palette,'any',broad,sz);if(W)feasible.push({palette,W});
 }
 return {mode,budget,sz,broad,feasible};
}
function refinedTest(r,actualBudget=r.budget){
 const table=build(r.mode),seen=new Set(),stats={nodes:0,tested:0},remain=[];
 for(const {palette} of r.feasible){
   if(r.mode==='tangent'){
    stats.tested++;const W=search(table,'tangent',palette,'nonaffine',stats,r.sz);if(W)remain.push({palette,W});continue;
   }
   const q=[1,2,3,4].map(h=>{const L=palette.filter(x=>x%5===h),v=[];
    for(let m=1;m<1<<L.length;m++){const p=L.filter((_,i)=>m&(1<<i));if(h===1&&!p.includes(1))continue;
     const unique=Math.max(0,2*p.length-actualBudget[h]);
     for(let g=0;g<1<<p.length;g++){const u=p.filter((_,i)=>g&(1<<i));if(u.length===unique)v.push({p,u});}
    }return v;
   });
   for(const a of q[0])for(const b of q[1])for(const c of q[2])for(const d of q[3]){
    const P=[a,b,c,d].flatMap(x=>x.p),U=[a,b,c,d].flatMap(x=>x.u),key=P.join()+'/'+U.join();
    if(seen.has(key))continue;seen.add(key);stats.tested++;const W=search(table,'ring',P,'noTriangle',stats,r.sz,new Set(U));if(W)remain.push({P,U,W});
   }
 }
 return {stats,remain};
}
function certify(size,good){
 const V=Array.from({length:25},(_,i)=>i),full=(1<<25)-1,b=i=>1<<i;
 const add=(a,d)=>((a%5+d%5)%5)+5*(((a/5|0)+(d/5|0))%5);
 const minus=d=>(5-d%5)%5+5*((5-(d/5|0))%5), norm=d=>((d%5)**2+2*(d/5|0)**2)%5;
 const goodDirs=V.filter(a=>good.includes(norm(a))),dirs=goodDirs.filter(a=>a<minus(a)).map(a=>{
  const a2=add(a,a), L=new Set([0,a,a2,minus(a),minus(a2)]),g=V.map(x=>V.reduce((m,y)=>{const d=add(y,minus(x));return !L.has(d)&&good.includes(norm(d))?m|b(y):m;},0));
  const lines=[...new Set(V.map(x=>[...L].reduce((m,l)=>m|b(add(x,l)),0)))];
  return {a,a2,good2:good.includes(norm(a2)),g,lines,f:V.map(x=>b(add(x,a))),s:V.map(x=>b(add(x,a2)))};
 });const out={size,good,count:0,covered:0,fail:0,witness:null};
 function component(S,g,x){let v=b(x),old=0;while(v!==old){old=v;for(let t=v;t;t&=t-1)v|=S&g[31-Math.clz32(t&-t)];}return v;}
 function check(U){out.count++;const S=full^U;
 for(const {a,a2,good2,g,lines,f,s} of dirs){
 let X=0,Y=0;for(let i=S;i;i&=i-1){const bit=i&-i,x=31-Math.clz32(bit);if(S&f[x])X|=bit;if(S&s[x])Y|=bit;}
 for(const l of lines)if((S&l)===l){const pt=31-Math.clz32(l&-l);if((component(X,g,pt)&l)===l){out.covered++;return;}}
 if(good2&&X&&Y&&component(X,g,31-Math.clz32(X&-X))===X&&component(Y,g,31-Math.clz32(Y&-Y))===Y){out.covered++;return;}
 }out.fail++;(out.remaining??=[]).push(V.filter(x=>U&b(x)));}
 const holes=25-size;
 function visit(z,k,m){if(k===holes){check(m);return;}for(let i=z;i<=25-(holes-k);i++)visit(i+1,k+1,m|b(i));}visit(1,1,1);return out;
}
function affineResidual(holes) {
 const hist={};let cases=0;
 for(const U of holes){
  const T=Array.from({length:25},(_,i)=>i).filter(i=>!U.includes(i));
  for(let u=0;u<5;u++)for(let v=0;v<5;v++)if(u||v){
   const code=(i,j)=>{const x=T[i]%5-T[j]%5,y=(T[i]/5|0)-(T[j]/5|0);
    return (x*x+2*y*y)%5+5*((2*x*y*u+4*y*y*v+1000)%5);};
   const S=[[],[],[],[],[]];for(let i=0;i<T.length;i++)for(let j=0;j<i;j++){
    const a=code(i,j);if(!S[a%5].includes(a))S[a%5].push(a);
   }
   if(S.some((L,h)=>L.length>[0,3,2,2,3][h]))continue;
   if(S.slice(1).some(L=>L.length!==2))throw Error('unexpected affine slot count');
   for(const A of S[1])for(const B of S[4]){
    const unique=new Set([A,B,...S[2],...S[3]]),label=(i,j)=>{
     const k=code(i,j);return unique.has(k)?k:null;};
    const eq=(a,b,c,d)=>label(a,b)!==null&&label(a,b)===label(c,d);
    const z=geomExact(T,eq,label);if(!z.bad)throw Error('open affine realization');
    hist[z.bad]=(hist[z.bad]||0)+1;cases++;
   }
  }
 }
 return {cases,hist};
}
function allNonaffine(rows,budget){
 const tab=build('tangent'),stats={nodes:0},hist={};let total=0;
 function inspect(points){
  total++;const T=points.map(x=>x%5+5*((x/25|0)%5)), label=(i,j)=>tab[points[i]][points[j]],seen=new Set();
  for(let i=0;i<T.length;i++)for(let j=0;j<i;j++)seen.add(label(i,j));
  if(seen.size!==10)throw Error('ambiguous true hues in a nonaffine candidate');
  const z=geomExact(T,(a,b,c,d)=>label(a,b)===label(c,d),label);
  if(!z.bad)throw Error('open nonaffine realization');hist[z.bad]=(hist[z.bad]||0)+1;
 }
 for(const {palette} of rows)search(tab,'tangent',palette,'nonaffine',stats,19,null,null,inspect);
 return {total,stats,hist};
}
function splitSlopes(budget) {
 const hist={};
 for(let u=0;u<5;u++)for(let v=0;v<5;v++)if(u||v){
  const X=Array.from({length:5},()=>new Set());
  for(let x=0;x<5;x++)for(let y=0;y<5;y++)if(x||y)X[(x*x+2*y*y)%5].add((2*x*y*u+4*y*y*v)%5);
  if(X.some((s,h)=>s.size>budget[h]))continue;
  const key=X.slice(1).map(s=>s.size).join(',');
  if(key!=='2,2,2,2')throw Error('unsplit affine hue classes');hist[key]=(hist[key]||0)+1;
 }
 return hist;
}
export {cohort,refinedTest};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
const output=[];
for(const B of [[0,3,3,2,2],[0,3,2,2,3]]) {
 const lifts=[];
 for(const mode of ['ring','tangent']){
  const r=cohort(B,19,mode),v=refinedTest(r);
  if(mode==='ring'&&v.remain.length)throw Error('uncleared ring lift');
  const tab=build(mode);
  for(const {palette,W} of r.feasible){
   if(W.length!==19)throw Error('invalid positive control');
   for(let i=0;i<W.length;i++)for(let j=0;j<i;j++)if(!palette.includes(tab[W[i]][W[j]]))throw Error('bad edge');
  }
  lifts.push({mode,broad:r.broad,feasible:r.feasible.length,firstPositive:r.feasible[0],refined:v.stats,
    survivingPalettes:v.remain.map(row=>row.palette),nonaffine:mode==='tangent'?allNonaffine(v.remain,B):null});
 }
 const good=[1,2,3,4].filter(h=>B[h]===2),graph=certify(19,good);
 output.push({B,lifts,slopes:splitSlopes(B),graph,affineRemainder:affineResidual(graph.remaining||[])});
}
console.log(JSON.stringify(output,null,2));
}
