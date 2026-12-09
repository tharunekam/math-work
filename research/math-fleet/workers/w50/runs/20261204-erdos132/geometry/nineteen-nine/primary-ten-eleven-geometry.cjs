'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs');
const {gradeFor}=require('./primary-accelerated-base.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {gram}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {exactPaletteSupport}=require('./exact-subset-palette-matching.cjs');
const {directionSystem}=require('./diameter-direction-chords.cjs');
const {convexLengthCones}=require('./convex-length-cones.cjs');
const {arbitraryPriority}=require('./primary-diameter-shell.cjs');
const {trapezoidProducts}=require('./trapezoid-products.cjs');
const {repeatedRank}=require('./repeated-boundary-rank.cjs');
const {diameterSixPoint}=require('./diameter-six-point-equality.cjs');

function board(n,i){
 if(n!==10&&n!==11)throw Error('ten or eleven endpoints required');
 const D=n===11?Array.from({length:11},(_,j)=>[j,(j+5)%11].sort((a,b)=>a-b)):graphOrbits(10,9,11)[i];
 if(n===10&&![194,198].includes(i))throw Error('not a surviving diagram');
 const idx=Array.from({length:n},()=>Array(n).fill(-1)),old=Array(n).fill(0),pairs=[],H=[];
 for(const [a,b] of D){old[a]|=1<<b;old[b]|=1<<a;}
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){idx[a][b]=idx[b][a]=pairs.length;pairs.push([a,b]);}
 const sides=Array.from({length:n},(_,a)=>{
  const far=Array.from({length:n-1},(_,j)=>(a+j+1)%n).filter(b=>(old[a]>>b)&1);
  return (1<<((far[0]+n-1)%n))|(1<<((far[far.length-1]+1)%n));
 });
 for(const [a,b]of pairs)if(!((old[a]>>b)&1)&&(sides[a]>>b&1)&&(sides[b]>>a&1))H.push(idx[a][b]);
 const base=gradeFor(n,D,nineQuartetTable(gram)),support=exactPaletteSupport(n);
 // All three supported diagrams force a two-contact outsider whose pins
 // have a common diameter mate. See the complete ten-site contact audit
 // and the odd-cycle argument in common-mate-gap.md.
 const mateGaps={
  ordinary:[{a:[-6,0,0,0,0,0,0,0,7],strict:true}],
  squared:[{a:[-109,0,0,0,0,0,0,0,10],strict:true}]
 };
 const angles=directionSystem(n,D,9),cones=convexLengthCones(n,9,n===10,mateGaps),order=arbitraryPriority(n,D);
 const products=trapezoidProducts(n,D,9);
 const transfer=diameterSixPoint(n,D,9);
 const boundary=Array.from({length:n},(_,a)=>idx[a][(a+1)%n]);
 const commonBoundary=n===10&&i===194?boundary.filter((_,a)=>a!==0&&a!==5):boundary;
 const baseForms=cones.ordinary.length;
 function withSignature(signature){
  if(n!==10)throw Error('contact labels use ten-site indexing');
  cones.ordinary.length=baseForms;
  const id=code=>idx[Math.floor(code/10)][code%10];
  for(const entry of signature.split('/').filter(Boolean)){
   const [op,a,b]=entry.split(':').map(Number),v=Math.floor(op/10),w=op%10;
   // 100 |VW| < 9 (|AB|+|BC|). A shared mate also forces every
   // other pin to have nearly equal distances to V and W.
   const add=tail=>cones.ordinary.push({terms:[[id(a),9],[id(b),9],...tail],strict:true});
   add([[id(op),-100]]);
   for(let z=0;z<n;z++)if(z!==v&&z!==w){
    add([[idx[v][z],100],[idx[w][z],-100]]);
    add([[idx[w][z],100],[idx[v][z],-100]]);
   }
  }
 }
 function seed(mask){
  if(mask<0||mask>=2**H.length)throw Error('bad penultimate mask');
  // Three-diameter paths and the two Ptolemy comparisons put every old
  // distance strictly above a genuine outsider-to-mate distance.
  const d=pairs.map(()=>126);
  D.forEach(([a,b])=>d[idx[a][b]]=256);
  H.forEach((e,j)=>{if(mask>>j&1)d[e]=128;});return d;
 }
 function grade(input){
  let seed=input;
  for(;;){
   const r=base({m:n,w:D,seed});if(!r.ok)return r;
   const p=support(r.domains);if(!p.ok)return p;
   if(p.changed){seed=r.domains;continue;}
   const equality=transfer(r.domains);if(!equality.ok)return equality;
   if(equality.changed){seed=r.domains;continue;}
   const t=products.test(r.domains);if(!t.ok)return t;
   if(t.changed){seed=r.domains;continue;}
   const oldChords=r.domains.filter(mask=>mask===128).length;
   const minimum=n===11?12-oldChords:
    (i===198?11-oldChords:Math.max(1,9-oldChords));
   const repeats=repeatedRank(r.domains,commonBoundary,minimum);
   if(!repeats.ok)return repeats;
   if(repeats.changed){seed=r.domains;continue;}
   const a=angles.test(r.domains);if(!a.ok)return a;
   const c=cones.run(r.domains);if(!c.ok)return c;
   return r;
  }
 }
 function advance(state,budget){
  const limit=state.nodes+budget;
  while(state.frontier.length&&state.nodes<limit){
   state.nodes++;
   const r=grade(state.frontier.pop());
   if(!r.ok){state.leaves[r.rule]=(state.leaves[r.rule]||0)+1;continue;}
   let pick=-1,width=100;
   for(const e of order){const mask=r.domains[e];let cnt=0;for(let m=mask;m;m&=m-1)cnt++;if(cnt>1&&cnt<width){pick=e;width=cnt;}}
   if(pick<0){state.words.push(r.domains.map(v=>32-Math.clz32(v)).join(''));continue;}
   state.expanded++;
   for(let m=r.domains[pick];m;m&=m-1){const d=r.domains.slice();d[pick]=m&-m;state.frontier.push(d);state.spawned++;}
  }
  if(state.nodes+state.frontier.length!==state.initial+state.spawned)throw Error('branch count mismatch');
  if(state.nodes!==state.expanded+state.words.length+Object.values(state.leaves).reduce((a,b)=>a+b,0))throw Error('node count mismatch');
  return state;
 }
 function start(masks){return {n,i,initial:masks.length,nodes:0,expanded:0,spawned:0,frontier:masks.map(seed),leaves:{},words:[]};}
 return {D,H,start,seed,grade,advance,withSignature};
}
module.exports={board};
