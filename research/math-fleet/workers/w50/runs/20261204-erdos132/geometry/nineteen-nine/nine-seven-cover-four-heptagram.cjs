'use strict';
const {tenFields}=require('./ten-core-seven-to-nineteen-nine.cjs');
const {reducePalette}=require('./seven-endpoint-six-distance.cjs');
const {anchor,observerRows}=require('./moving-spectrum-slices.cjs');
const {classifier}=require('./moving-octad-observers.cjs');
const {canonicalMetric}=require('./canonical-small-metric.cjs');
const {candidates}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {field}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
function resultWord(word,a,b,c){
  const w=Array.from(word,Number),A=Array.from({length:9},()=>Array(9).fill(-1));let e=0;
  for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)A[i][j]=A[j][i]=w[e++];
  for(let i=0;i<7;i++){A[i][7]=A[7][i]=a[i];A[i][8]=A[8][i]=b[i];}
  A[7][8]=A[8][7]=c;
  for(let u=0;u<9;u++)for(let v=u+1;v<9;v++){
    let mask=0;for(let i=0;i<9;i++)if(i!==u&&i!==v)for(let j=i+1;j<9;j++)if(j!==u&&j!==v)mask|=1<<A[i][j];
    if(mask!==127)return null;
  }
  return canonicalMetric(A.flatMap((r,i)=>r.slice(i+1)),9);
}
function gradeField(w,rec){
  const K=field(rec.f),L=rec.lengths.map(t=>K.coefficients(t));
  if(L.some((x,i)=>K.isZero(x)||L.slice(0,i).some(y=>K.eq(x,y))))return {empty:'coincident ranks'};
  let cell,p=1009;
  for(let i=0;i<40;i++){
    try{cell=candidates(w,rec,p,7);break;}catch(e){
      if(e.message==='bad Gram placement')return {empty:'nonplanar Gram matrix'};
      if(!/degenerate template|singular modular/.test(e.message))throw e;p+=100;
    }
  }
  if(!cell)return {open:'no nonsingular reduction'};
  const rank=new Map(cell.labels.map((c,j)=>[c,j])),sites=[];
  for(const point of cell.nonpins){
    const spokes=cell.pins.map(q=>rank.get(cell.dist(point.x,q)));
    if(spokes.every(k=>k!==undefined&&k<6))sites.push({x:point.x,spokes});
  }
  let pairs=0;const words=new Set();
  for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){
    const c=rank.get(cell.dist(sites[i].x,sites[j].x));if(c===undefined||c===6)continue;pairs++;
    const s=resultWord(w,sites[i].spokes,sites[j].spokes,c);if(s)words.add(s);
  }
  return {p:cell.p,z:cell.z,sites:sites.length,pairs,words:[...words]};
}
function check(rankWord){
  const w=Array.from(rankWord,c=>+c-1),h=tenFields(w,true);
  if(!h.open){
    if(!h.spec)return {rankWord,...h};
    return {rankWord,rounds:h.rounds,rank:h.rank,polynomial:h.spec.f,grades:h.factors.map(f=>({f,...gradeField(w,reducePalette(f,h.spec.polys))}))};
  }
  const state=anchor(w,7),order=[0,3,6,2,5,1,4],r={rankWord,base:[state.cell.source,state.cell.target],finite:[],generic:[],nodes:Array(8).fill(0),leaves:{}};
  const evaluate=classifier(state.cell,w,null,r,rec=>gradeField(w,rec));
  const A=state.A,spokes=[],covers=[];
  // After deleting one endpoint and the other visitor, seven distances must
  // remain. Each color supported by that endpoint needs a second contact.
  for(let v=0;v<7;v++){
    let mask=0;for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)if(i!==v&&j!==v)mask|=1<<A[i][j];
    for(let c=0;c<7;c++)if(!(mask>>c&1))covers.push([v,c]);
  }
  const hit=k=>{r.leaves[k]=(r.leaves[k]||0)+1;};
  function visit(h){
    r.nodes[h]++;
    for(const [v,c] of covers)if(!order.some((i,k)=>i!==v&&(k>=h||spokes[k]===c))){hit('seven-site core');return;}
    if(h>=3){
      const z=evaluate(observerRows(state,order.slice(0,h),spokes));
      if(z.empty){hit('empty');return;}if(z.finite!==undefined){hit('finite');return;}
      if(h===7){const p=Array(7);order.forEach((v,i)=>p[v]=spokes[i]);r.generic.push(p.join(''));hit('generic');return;}
    }
    for(let j=0;j<6;j++){spokes.push(j);visit(h+1);spokes.pop();}
  }
  visit(0);
  const words=new Set();const P=[...new Set(r.generic)].map(s=>Array.from(s,Number));
  for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)for(let c=0;c<6;c++){
    const s=resultWord(w,P[i],P[j],c);if(s)words.add(s);
  }
  r.joint=[...words];return r;
}
module.exports={check,gradeField,resultWord};
if(require.main===module)console.log(JSON.stringify(check(process.argv[2])));
