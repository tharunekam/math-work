'use strict';
const {anchor}=require('./moving-spectrum-slices.cjs');
const {mixedRows}=require('./ten-core-seven-to-nineteen-nine.cjs');
const {classifier}=require('./moving-octad-observers.cjs');
const {field,gramBasis}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
const {candidates}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {canonicalMetric}=require('./canonical-small-metric.cjs');
const symmetry=require('./anchored-observer-symmetry.cjs');
const sixIndex=require('./six-core-exchange-index.cjs');
const {independentRows,independentObserverRows}=require('./modular-observer-rank.cjs');
function matrix(word){
 const A=Array.from({length:6},()=>Array(6).fill(-1));let k=0;
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)A[i][j]=A[j][i]=word[k++];return A;
}
function nineWord(A,S,M,accepts=null){
 const D=A.map((r,i)=>[...r,...S.map(s=>s[i])]);
 for(let t=0;t<3;t++)D.push([...S[t],...M[t]]);
 for(let u=0;u<9;u++)for(let v=u+1;v<9;v++){let mask=0;
   for(let i=0;i<9;i++)if(i!==u&&i!==v)for(let j=i+1;j<9;j++)if(j!==u&&j!==v)mask|=1<<D[i][j];
   if(mask!==127)return null;
 }
 if(accepts)for(let a=0;a<9;a++)for(let b=a+1;b<9;b++)for(let c=b+1;c<9;c++){
  const vertices=Array.from({length:9},(_,i)=>i).filter(i=>i!==a&&i!==b&&i!==c),pins=vertices.slice(0,5),x=vertices[5];
  const raw=sixIndex.edges.map(([i,j])=>D[pins[i]][pins[j]]),spokes=pins.map(i=>D[i][x]),mask=raw.concat(spokes).reduce((m,k)=>m|1<<k,0);
  if(mask!==127&&!accepts(raw,spokes))return null;
 }
 return canonicalMetric(D.flatMap((r,i)=>r.slice(i+1)),9);
}
function finite(w,rec,book=null){
 const K=field(rec.f),L=rec.lengths.map(t=>K.coefficients(t));if(L.length!==7)throw Error('all seven labels required');
 if(L.some((x,i)=>K.isZero(x)||L.slice(0,i).some(y=>K.eq(x,y))))return {empty:'coincident ranks'};
 if(!gramBasis(w,L,K))return {empty:'six collinear pins excluded in the fourteen/eight board'};
 let p=1009,cell;for(let i=0;i<40;i++){try{cell=candidates(w,rec,p,7);break;}
   catch(e){if(e.message==='bad Gram placement')return {empty:'nonplanar Gram matrix'};if(!/degenerate template|singular modular/.test(e.message))throw e;p+=100;}}
 if(!cell)return {open:'no usable planar frame'};
 const rank=new Map(cell.labels.map((x,i)=>[x,i])),A=matrix(w),existing=w.reduce((m,k)=>m|1<<k,0),xs=[];
 for(const t of cell.nonpins){const spokes=cell.pins.map(q=>rank.get(cell.dist(t.x,q)));if(spokes.includes(undefined))continue;
   if(spokes.reduce((m,j)=>m|1<<j,existing)===127)xs.push({x:t.x,spokes});}
 const words=new Set(),accepts=book?sixIndex.resolver(book):null;let attempts=0;for(let i=0;i<xs.length;i++)for(let j=0;j<i;j++){
   const a=rank.get(cell.dist(xs[i].x,xs[j].x));if(a===undefined)continue;
   for(let k=0;k<j;k++){const b=rank.get(cell.dist(xs[i].x,xs[k].x)),c=rank.get(cell.dist(xs[j].x,xs[k].x));if(b===undefined||c===undefined)continue;
     attempts++;const z=nineWord(A,[xs[i].spokes,xs[j].spokes,xs[k].spokes],[[-1,a,b],[a,-1,c],[b,c,-1]],accepts);if(z)words.add(z);
   }
 }return {p:cell.p,z:cell.z,sites:xs.length,attempts,words:[...words]};
}
function sliceSix(pattern,first,last,book=null){
 const w=Array.from(pattern,Number),q=1+Math.max(...w);
 if(w.length!==15||q<4||q>6)throw Error('six pins with four through six distances required');
 const state=anchor(w,7),A=state.A,order=[0];
 if(state.q!==7||state.cell.coeff.length!==7)throw Error('full seven-variable palette required');
 while(order.length<6){let next=-1,score=-1;for(let j=0;j<6;j++)if(!order.includes(j)){
   const s=[...order,j],a=new Set();for(let u=0;u<s.length;u++)for(let v=u+1;v<s.length;v++)a.add(A[s[u]][s[v]]);
   if(a.size>score){score=a.size;next=j;}}order.push(next);}
 const r={word:w.join(''),q,first,last,order,base:[state.cell.source,state.cell.target],finite:[],generic:[],nodes:Array(7).fill(0),leaves:{}};
 const evalSlice=classifier(state.cell,w,null,r,rec=>finite(w,rec,book),12),spokes=[],all=w.reduce((m,k)=>m|1<<k,0);
 const group=symmetry.group(A,7),canonical=symmetry.prefixTest(group,order);r.automorphisms=group.length;r.maximumSpectrumDimension=12;r.strategy='complete observer profiles with certified modular row selection';
 const compatible=book?sixIndex.compile(A,order,book):()=>true;if(book){r.hereditarySix=book.patternIds?.length??831;r.indexGeneration=book.generation??0;r.allNineSixSubsetsChecked=true;}
 const mark=k=>{r.leaves[k]=(r.leaves[k]||0)+1;};
 function visit(h,mask){
   r.nodes[h]++;if(!compatible(spokes)){mark('closed six-site spectrum');return;}if(!canonical(spokes)){mark('equivalent observer prefix');return;}let missing=0;for(let j=0;j<7;j++)if(!(mask>>j&1))missing++;
   if(missing>6-h){mark('missing seven-site palette');return;}
   if(h===6){const reduced=independentObserverRows(state,order,spokes);if(reduced.empty){mark('full cubic rank modulo a good prime');return;}const v=evalSlice(reduced.rows);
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

function joinAlgebraic(pattern,parts,book=null){
 const accepts=book?sixIndex.resolver(book):null;
 const w=Array.from(pattern,Number),A=matrix(w),state=anchor(w,7),profiles=[...new Set(parts.flatMap(p=>p.generic))].map(x=>Array.from(x,Number));
 const result={profiles:profiles.length,pairs:0,finite:[],genericPairs:[],words:[]},evaluate=classifier(state.cell,w,null,result,rec=>finite(w,rec,book),12);
 const live=profiles.map(()=>profiles.map(()=>0));
 for(let i=0;i<profiles.length;i++)for(let j=0;j<i;j++)for(let c=0;c<7;c++){
   const D=A.map((r,k)=>[...r,profiles[i][k],profiles[j][k]]);
   D.push([...profiles[i],-1,c],[...profiles[j],c,-1]);
   let ok=true;for(let omit=0;omit<8;omit++){
     let mask=0;for(let a=0;a<8;a++)if(a!==omit)for(let b=a+1;b<8;b++)if(b!==omit)mask|=1<<D[a][b];
     if(mask!==127){ok=false;break;}
   }if(!ok)continue;
   if(accepts){for(let omit=0;omit<8&&ok;omit++)for(let other=omit+1;other<8&&ok;other++){
     const vertices=Array.from({length:8},(_,i)=>i).filter(i=>i!==omit&&i!==other),pins=vertices.slice(0,5),x=vertices[5],raw=sixIndex.edges.map(([i,j])=>D[pins[i]][pins[j]]),v=pins.map(i=>D[i][x]);
     const mask=raw.concat(v).reduce((m,c)=>m|1<<c,0);if(mask!==127&&!accepts(raw,v))ok=false;
   }if(!ok)continue;}
   result.pairs++;const word=D.flatMap((r,k)=>r.slice(k+1)),reduced=independentRows(state,mixedRows(word,8,true,7));
   if(reduced.empty)continue;
   const t=evaluate(reduced.rows);if(!t.empty&&t.finite===undefined){live[i][j]|=1<<c;live[j][i]|=1<<c;result.genericPairs.push([i,j,c]);}
 }
 const words=new Set();
 for(let i=0;i<profiles.length;i++)for(let j=0;j<i;j++)if(live[i][j])for(let k=0;k<j;k++)if(live[i][k]&&live[j][k]){
   for(let a=live[i][j];a;a&=a-1)for(let b=live[i][k];b;b&=b-1)for(let c=live[j][k];c;c&=c-1){
     const x=31-Math.clz32(a&-a),y=31-Math.clz32(b&-b),z=31-Math.clz32(c&-c);
     const h=nineWord(A,[profiles[i],profiles[j],profiles[k]],[[-1,x,y],[x,-1,z],[y,z,-1]],accepts);if(h)words.add(h);
   }
 }
 result.words=[...words];return result;
}

module.exports={finite,sliceSix,join,joinAlgebraic,nineWord};
