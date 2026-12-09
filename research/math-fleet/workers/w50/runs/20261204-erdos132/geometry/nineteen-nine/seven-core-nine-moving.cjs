'use strict';
const {anchor}=require('./moving-spectrum-slices.cjs');
const {independentObserverRows}=require('./modular-observer-rank.cjs');
const {classifier}=require('./moving-octad-observers.cjs');
const {fullOld}=require('./seven-core-exchange-eight-fields.cjs');
const {canonicalMetric}=require('./canonical-small-metric.cjs');
const symmetry=require('./anchored-observer-symmetry.cjs');
const {E6,resolver,compile}=require('./seven-core-transversal-index.cjs');

// A seven-set with at most six colors must be in the moving catalogue once
// the separate rigid nine-point bound has been applied. Undefined data keeps
// the unrestricted search for replaying the earlier overestimates.
function allowedSeven(A,pins,V,book){
  let mask=0;const raw=E6.map(([i,j])=>A[pins[i]][pins[j]]);
  for(const k of raw)mask|=1<<k;for(const k of V)mask|=1<<k;
  return mask===127||book.accepts(raw,V);
}

function movingNine(pattern,first=0,last=7,small=null) {
  const w=Array.from(pattern,Number),state=anchor(w,7),A=state.A;
  if(A.length!==7||state.q!==7||state.cell.coeff.length!==7)throw Error('full seven-rank ambient core required');
  const original=new Set(w),order=[0];
  while(order.length<7){
    let chosen=-1,score=-1;
    for(let j=0;j<7;j++)if(!order.includes(j)){
      const p=[...order,j],seen=new Set();
      for(let k=0;k<p.length;k++)for(let l=k+1;l<p.length;l++)seen.add(A[p[k]][p[l]]);
      if(seen.size>score){score=seen.size;chosen=j;}
    }
    order.push(chosen);
  }
  const r={word:w.join(''),first,last,order,base:[state.cell.source,state.cell.target],paletteVariables:7,
    finite:[],generic:[],nodes:Array(8).fill(0),leaves:{}};
  const compatible=small?compile(A,order,small):()=>true;
  if(small)r.sevenCoreRestriction='X64 after the 1724 finite nine-word checks';
  const evalSlice=classifier(state.cell,w,small,r,rec=>fullOld(w,rec,small,9),12);
  const group=symmetry.group(A,7),canonical=symmetry.prefixTest(group,order);
  r.automorphisms=group.length;r.maximumSpectrumDimension=12;r.strategy='four-spoke calibration with hereditary prefixes and certified modular row selection';
  const spokes=[],count=Array(7).fill(0);
  function leaf(k){r.leaves[k]=(r.leaves[k]||0)+1;}
  function visit(h){
    r.nodes[h]++;
    if(!canonical(spokes)){leaf('equivalent observer prefix');return;}
    if(!compatible(spokes)){leaf('covered-by-rigid-nine');return;}
    let missing=0;for(let j=0;j<7;j++)if(!original.has(j)&&!count[j])missing++;
    if(missing>7-h){leaf('eight-site-palette');return;}
    if(h>=4){
      const reduced=independentObserverRows(state,order.slice(0,h),spokes);
      if(reduced.empty){leaf('full cubic rank modulo a good prime');return;}
      const z=evalSlice(reduced.rows);
      if(z.empty){leaf('zero');return;}if(z.finite!==undefined){leaf('finite');return;}
      if(h===7){const p=Array(7);order.forEach((v,i)=>p[v]=spokes[i]);r.generic.push(p.join(''));leaf('generic');return;}
    }
    for(let j=h?0:first;j<(h?7:last);j++){
      if(count[j]===6)continue;
      count[j]++;spokes.push(j);visit(h+1);spokes.pop();count[j]--;
    }
  }
  visit(0);r.generic=symmetry.expand(r.generic,group);return r;
}
function joinTwo(pattern,records,small=null){
  const book=small?resolver(small):null;
  const A=Array.from({length:7},()=>Array(7).fill(-1));let k=0;
  for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)A[i][j]=A[j][i]=Number(pattern[k++]);
  const profiles=[...new Set(records.flatMap(r=>r.generic))].map(s=>Array.from(s,Number)),words=new Set();let assignments=0;
  for(let p=0;p<profiles.length;p++)for(let q=p+1;q<profiles.length;q++)for(let c=0;c<7;c++){
    assignments++;const u=profiles[p],v=profiles[q],D=A.map((r,i)=>[...r,u[i],v[i]]);
    D.push([...u,-1,c],[...v,c,-1]);const count=Array(7).fill(0),deg=D.map(()=>Array(7).fill(0)),word=[];
    for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){const t=D[i][j];count[t]++;deg[i][t]++;deg[j][t]++;word.push(t);}
    if(deg.some(r=>r.some((v,c)=>v===count[c])))continue;
    if(book){let ok=true;for(let i=0;i<9&&ok;i++)for(let j=i+1;j<9&&ok;j++){
      const t=Array.from({length:9},(_,k)=>k).filter(k=>k!==i&&k!==j),pins=t.slice(0,6),v=t[6];
      if(!allowedSeven(D,pins,pins.map(k=>D[k][v]),book))ok=false;
    }if(!ok)continue;}
    words.add(canonicalMetric(word,9));
  }
  return {profiles:profiles.length,assignments,words:[...words]};
}
module.exports={movingNine,joinTwo};
