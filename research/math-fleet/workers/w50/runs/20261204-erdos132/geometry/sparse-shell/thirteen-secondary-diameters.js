'use strict';
const {radial,ordinal,perimeter,testPrincipal,mixed,gram,branch,congruentFrames,circlePtolemyCheck}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {absoluteQuartets}=require('../../certificates/seventeen-diameter-graphs/verify_lower_endpoints.js');
const {eightSubsetHues}=require('./eight-subset-hues.js');
const {matchingDirectionOrder}=require('./matching-direction-order.js');
const {pathOrder}=require('./diameter-path-order.js');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');
function pairs(m){const e=[];for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)e.push([a,b]);return e;}
function pop(n){let k=0;for(;n;n&=n-1)k++;return k;}
function diameterGraphs(m,minimumCover=6){
 const e=pairs(m),id=Array.from({length:m},()=>[]);e.forEach(([a,b],i)=>id[a][b]=id[b][a]=i);
 const end=e.map(([a,b])=>1<<a|1<<b),all=(1<<m)-1,adj=e.map(([a,b],i)=>e.map(([c,d],j)=>(end[i]&end[j])!==0 || ((a<c && c<b) !== (a<d && d<b))));
 const maps=[];for(let k=0;k<m;k++)for(const sign of [1,-1])maps.push(e.map(([a,b])=>id[(k+sign*a+m)%m][(k+sign*b+m)%m]));
 const graph=[],seen=new Set(),records=[];
 function cover(g){if(!g.length)return 0;return 1+Math.min(...e[g[0]].map(a=>cover(g.filter(i=>!e[i].includes(a)))));}
 function visit(vertices,allowed){
  if(vertices===all){const key=graph.join(',');if(!seen.has(key)){
   const orbit=maps.map(t=>graph.map(i=>t[i]).sort((a,b)=>a-b));for(const q of orbit)seen.add(q.join(','));
   const c=cover(graph);if(c>=minimumCover)records.push({w:graph.slice(),cover:c});
  }}
  if(allowed.reduce((u,i)=>u|end[i],vertices)!==all)return;
  for(let j=0;j<allowed.length;j++){const i=allowed[j];graph.push(i);visit(vertices|end[i],allowed.slice(j+1).filter(k=>adj[i][k]));graph.pop();}
 }
 visit(0,e.map((_,i)=>i));return records;
}
function makeGrade(m,bits,limit,physicalPaths=false,fullSubset=false){
 const hall=eightSubsetHues(m);const ed=pairs(m),sub=[];for(let t=0;t<1<<m;t++)if(pop(t)===8)sub.push(ed.flatMap(([a,b],j)=>((t>>a)&(t>>b)&1)?[j]:[]));
 // Every eight chosen endpoints require seven different distances in this branch.
 function subpalette(ds){for(const which of sub){let have=0;for(const i of which)have|=ds[i];if(have!==191)return 'eight-six';}return null;}
 const C={9:7,10:9,11:11,12:13,13:16}[m];if(!(m*m*49>(C+1)*484))throw Error('perimeter inequality');
 const charge=testPrincipal(perimeter(C)),angles=angleTest(m,5),pc=new Map(),cache=new Map();
 const base=congruentFrames(bits?ordinal(bits,96,radial):radial,5),check=(m,ds,f,g)=>mixed(m,ds,f,charge,g);
 return g=>{const dirs=matchingDirectionOrder(m,g.w);const path=physicalPaths?pathOrder(m,g.w):null;const seed=g.seed?g.seed.slice():ed.map(()=>63);g.w.forEach(i=>seed[i]=128);
  function prop(arg){let z;for(;;){z=base(arg);if(!z.ok)return z;if(!path)break;const p=path(z.domains);if(!p.ok)return p;const h=fullSubset?hall(z.domains):{ok:true,changed:false};if(!h.ok)return h;const u=fullSubset?dirs(z.domains):{ok:true,changed:false};if(!u.ok)return u;if(!p.changed&&!h.changed&&!u.changed)break;arg={...arg,seed:z.domains};}const why=subpalette(z.domains)??angles(z.domains,z.circles)??circlePtolemyCheck(m,z.domains,z.circles,pc);return why?{ok:false,rule:why}:z;}
  const a=prop({m,w:g.w,seed});if(!a.ok)return {closed:true,root:a.rule};
  const why=check(m,a.domains,cache,gram);if(why)return {closed:true,root:why};
  return branch(m,{g,domains:a.domains},limit,prop,check,gram,cache);
 };
}
module.exports={diameterGraphs,makeGrade};
if(require.main===module){const m=Number(process.argv[2]),budget=Number(process.argv[3]||65),C={9:7,10:9,11:11,12:13,13:16}[m];const rows=diameterGraphs(m),grade=makeGrade(m,process.argv.includes("--no-quartet")?null:absoluteQuartets([C])[0].bits,budget);
 for(const g of rows)console.log(JSON.stringify({m,...g,...grade(g)}));}
