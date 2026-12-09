'use strict';
const {anchor}=require('./moving-spectrum-slices.cjs');
const {independentObserverRows}=require('./modular-observer-rank.cjs');
const {classifier}=require('./moving-octad-observers.cjs');
const {candidates}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {field}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
const {gradeField:atNineteen}=require('./ten-core-seven-to-nineteen-nine.cjs');
const symmetry=require('./anchored-observer-symmetry.cjs');

function fixedEighth(pattern,record){
 const K=field(record.f),L=record.lengths.map(t=>K.coefficients(t));
 if(L.some((v,i)=>K.isZero(v)||L.slice(0,i).some(w=>K.eq(v,w))))return {empty:'coincident rank labels'};
 let c,p=1009;for(let j=0;j<40;j++){
   try{c=candidates(pattern,record,p,8);break;}catch(e){
     if(e.message==='bad Gram placement')return {empty:'nonplanar old frame'};
     if(!/degenerate template|singular modular/.test(e.message))throw e;p+=100;
   }
 }
 if(!c)return {open:'no planar reduction'};
 const allowed=new Set(c.labels),fresh=c.labels[7],points=c.nonpins.filter(x=>c.pins.some(y=>c.dist(x.x,y)===fresh)).map(x=>x.x);
 const edge=points.map(x=>points.map(y=>allowed.has(c.dist(x,y)))),chosen=[];let maximum=0,witness=null;
 function visit(remaining){
   maximum=Math.max(maximum,chosen.length);if(chosen.length===5){witness=chosen.slice();return;}
   for(let i=0;i<remaining.length&&!witness;i++){if(chosen.length+remaining.length-i<=maximum)return;
     const j=remaining[i];chosen.push(j);visit(remaining.slice(i+1).filter(k=>edge[j][k]));chosen.pop();
   }
 }
 visit(points.map((_,i)=>i));
 const r={p:c.p,z:c.z,points:points.length,maximumThroughFourteen:9+maximum,witness};
 if(witness)r.atNineteen=atNineteen(pattern,{...record,lengths:record.lengths.slice(0,7)},1);
 return r;
}
function movingNine(word,first=0,last=8){
 const w=Array.from(word,Number);if(w.length!==36||new Set(w).size!==7)throw Error('nine sites and seven labels expected');
 const state=anchor(w,8),A=state.A,order=[0];
 if(state.q!==8||state.cell.coeff.length!==8)throw Error('eight-variable observer required');
 while(order.length<9){let select=-1,best=-1;for(let j=0;j<9;j++)if(!order.includes(j)){
   const p=[...order,j],seen=new Set();for(let a=0;a<p.length;a++)for(let b=a+1;b<p.length;b++)seen.add(A[p[a]][p[b]]);
   if(seen.size>best){best=seen.size;select=j;}}
   order.push(select);
 }
 const group=symmetry.group(A,8),canonical=symmetry.prefixTest(group,order),r={word,first,last,order,base:[state.cell.source,state.cell.target],finite:[],generic:[],nodes:Array(10).fill(0),leaves:{},automorphisms:group.length,maximumSpectrumDimension:12};
 const evaluate=classifier(state.cell,w,null,r,rec=>fixedEighth(w,rec),12),spokes=[],freq=Array(8).fill(0),mark=k=>{r.leaves[k]=(r.leaves[k]||0)+1;};
 function visit(h){
   r.nodes[h]++;if(!canonical(spokes)){mark('equivalent profile');return;}
   if(h===9&&!freq[7]){mark('ten-seven excluded');return;}
   if(h>=3){const reduced=independentObserverRows(state,order.slice(0,h),spokes);if(reduced.empty){mark('full cubic rank modulo a good prime');return;}const v=evaluate(reduced.rows);
     if(v.empty){mark('zero');return;}if(v.finite!==undefined){mark('finite');return;}
     if(h===9){const p=Array(9);order.forEach((v,i)=>p[v]=spokes[i]);r.generic.push(p.join(''));mark('generic');return;}
   }
   for(let j=h?0:first;j<(h?8:last);j++){if(freq[j]===6)continue;spokes.push(j);freq[j]++;visit(h+1);freq[j]--;spokes.pop();}
 }
 visit(0);r.generic=symmetry.expand(r.generic,group);return r;
}
module.exports={movingNine,fixedEighth};
if(require.main===module)console.log(JSON.stringify(movingNine(process.argv[2],+(process.argv[3]||0),+(process.argv[4]||8))));
