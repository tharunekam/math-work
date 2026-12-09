'use strict';
const {anchor,observerRows}=require('./moving-spectrum-slices.cjs');
const {classifier}=require('./moving-octad-observers.cjs');
const {field}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
const {candidates}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {canonicalMetric}=require('./canonical-small-metric.cjs');
const symmetry=require('./anchored-observer-symmetry.cjs');
function matrix(word){
 const A=Array.from({length:6},()=>Array(6).fill(-1));let k=0;
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)A[i][j]=A[j][i]=word[k++];return A;
}
function nineWord(A,S,M){
 const D=A.map((r,i)=>[...r,...S.map(s=>s[i])]);
 for(let t=0;t<3;t++)D.push([...S[t],...M[t]]);
 for(let u=0;u<9;u++)for(let v=u+1;v<9;v++){let mask=0;
   for(let i=0;i<9;i++)if(i!==u&&i!==v)for(let j=i+1;j<9;j++)if(j!==u&&j!==v)mask|=1<<D[i][j];
   if(mask!==127)return null;
 }return canonicalMetric(D.flatMap((r,i)=>r.slice(i+1)),9);
}
function finite(w,rec){
 const K=field(rec.f),L=rec.lengths.map(t=>K.coefficients(t));if(L.length!==7)throw Error('all seven labels required');
 if(L.some((x,i)=>K.isZero(x)||L.slice(0,i).some(y=>K.eq(x,y))))return {empty:'coincident ranks'};
 let p=1009,cell;for(let i=0;i<40;i++){try{cell=candidates(w,rec,p,7);break;}
   catch(e){if(e.message==='bad Gram placement')return {empty:'nonplanar Gram matrix'};if(!/degenerate template|singular modular/.test(e.message))throw e;p+=100;}}
 if(!cell)return {open:'no usable planar frame'};
 const rank=new Map(cell.labels.map((x,i)=>[x,i])),A=matrix(w),existing=w.reduce((m,k)=>m|1<<k,0),xs=[];
 for(const t of cell.nonpins){const spokes=cell.pins.map(q=>rank.get(cell.dist(t.x,q)));if(spokes.includes(undefined))continue;
   if(spokes.reduce((m,j)=>m|1<<j,existing)===127)xs.push({x:t.x,spokes});}
 const words=new Set();let attempts=0;for(let i=0;i<xs.length;i++)for(let j=0;j<i;j++){
   const a=rank.get(cell.dist(xs[i].x,xs[j].x));if(a===undefined)continue;
   for(let k=0;k<j;k++){const b=rank.get(cell.dist(xs[i].x,xs[k].x)),c=rank.get(cell.dist(xs[j].x,xs[k].x));if(b===undefined||c===undefined)continue;
     attempts++;const z=nineWord(A,[xs[i].spokes,xs[j].spokes,xs[k].spokes],[[-1,a,b],[a,-1,c],[b,c,-1]]);if(z)words.add(z);
   }
 }return {p:cell.p,z:cell.z,sites:xs.length,attempts,words:[...words]};
}
function sliceSix(pattern,first,last){
 const w=Array.from(pattern,Number),q=1+Math.max(...w);
 if(w.length!==15||q<4||q>6)throw Error('six pins with four through six distances required');
 const state=anchor(w,7),A=state.A,order=[0];
 if(state.q!==7||state.cell.coeff.length!==7)throw Error('full seven-variable palette required');
 while(order.length<6){let next=-1,score=-1;for(let j=0;j<6;j++)if(!order.includes(j)){
   const s=[...order,j],a=new Set();for(let u=0;u<s.length;u++)for(let v=u+1;v<s.length;v++)a.add(A[s[u]][s[v]]);
   if(a.size>score){score=a.size;next=j;}}order.push(next);}
 const r={word:w.join(''),q,first,last,order,base:[state.cell.source,state.cell.target],finite:[],generic:[],nodes:Array(7).fill(0),leaves:{}};
 const evalSlice=classifier(state.cell,w,null,r,rec=>finite(w,rec)),spokes=[],all=w.reduce((m,k)=>m|1<<k,0);
 const group=symmetry.group(A,7),canonical=symmetry.prefixTest(group,order);r.automorphisms=group.length;
 const mark=k=>{r.leaves[k]=(r.leaves[k]||0)+1;};
 function visit(h,mask){
   r.nodes[h]++;if(!canonical(spokes)){mark('equivalent observer prefix');return;}let missing=0;for(let j=0;j<7;j++)if(!(mask>>j&1))missing++;
   if(missing>6-h){mark('missing seven-site palette');return;}
   if(h>=3){const v=evalSlice(observerRows(state,order.slice(0,h),spokes));
     if(v.empty){mark('empty');return;}if(v.finite!==undefined){mark('finite');return;}
     if(h===6){const s=Array(6);order.forEach((j,t)=>s[j]=spokes[t]);r.generic.push(s.join(''));mark('generic');return;}}
   for(let j=h?0:first;j<(h?7:last);j++){spokes.push(j);visit(h+1,mask|1<<j);spokes.pop();}
 }
 visit(0,all);r.generic=symmetry.expand(r.generic,group);return r;
}
function join(pattern,parts){
 const A=matrix(pattern),P=[...new Set(parts.flatMap(t=>t.generic))].map(s=>Array.from(s,Number)),words=new Set();let attempts=0;
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let a=0;a<7;a++)for(let b=0;b<7;b++)for(let c=0;c<7;c++){
   attempts++;const z=nineWord(A,[P[i],P[j],P[k]],[[-1,a,b],[a,-1,c],[b,c,-1]]);if(z)words.add(z);
 }return {profiles:P.length,attempts,words:[...words]};
}
module.exports={finite,sliceSix,join,nineWord};
