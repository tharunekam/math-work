'use strict';
const {makeGrade}=require('./seventeen-eight-shell.cjs');
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {diameterFanAngles}=require('./diameter-fan-angles.cjs');
const {paletteWitnesses}=require('./palette-witnesses.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {gram}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');

function searchSides(n,edges,grade,limit,terminal=null){
 const id=Array.from({length:n},()=>[]);let serial=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=serial++;
 const top=new Set(edges.map(([a,b])=>id[a][b])),sides=[];
 for(let a=0;a<n;a++)for(const step of [1,-1]){
  const arc=[];for(let k=1;k<n;k++){const i=id[a][(a+k*step+n)%n];if(top.has(i))break;arc.push(i);}if(arc.length)sides.push(arc);
 }
 const leaves={},record=k=>{leaves[k]=(leaves[k]||0)+1;};let nodes=0,frontier=0;
 function visit(seed){
  if(nodes>=limit){frontier++;return;}nodes++;
  const g=grade({m:n,w:edges,seed});if(!g.ok){record(g.rule);return;}
  const d=g.domains;let best=0,selected=null,assignments=null;
  for(const arc of sides){
   const unknown=arc.filter(i=>(d[i]&(d[i]-1))!==0).length;if(!unknown)continue;
   const options=[],word=[];
   function matches(j,prev){if(j===arc.length){options.push(word.slice());return;}
    const tail=prev?d[arc[j]]&~(2*prev-1):d[arc[j]];
    for(let v=tail;v;v&=v-1){const bit=v&-v;word.push(bit);matches(j+1,bit);word.pop();}}
   matches(0,0);if(!options.length){record('empty-ordered-side');return;}
   const score=unknown/(options.length-0.6);if(score>best){best=score;selected=arc;assignments=options;}
  }
  if(!assignments){const why=terminal&&terminal(d);if(why)record(why);else{frontier++;record('complete');}return;}
  for(const word of assignments){const next=d.slice();selected.forEach((i,j)=>{next[i]=word[j];});visit(next);}
 }
 visit(undefined);return {nodes,frontier,leaves};
}
function prepare(n,edges,T){
 const base=makeGrade(n,edges,7,T,8,12),fan=diameterFanAngles(n,edges),P=paletteWitnesses(n,8,[[8,7],[12,8]]),angle=angleTest(n,7,false);
 return a=>{let seed=a.seed;for(;;){const r=base({...a,seed});if(!r.ok)return r;
  const x=fan(r.domains);if(!x.ok)return x;const y=P(r.domains);if(!y.ok)return y;
  if(x.changed||y.changed){seed=r.domains;continue;}
  const u=angle(r.domains,r.circles);return u?{ok:false,rule:u}:r;}};
}
function setup(n){const T=nineQuartetTable(gram);
 const shapes=graphOrbits(n,8,n).map((edges,i)=>({edges,i})).filter(z=>coverAtMost(z.edges,4)&&!coverAtMost(z.edges,3));
 return (start,end,limit)=>shapes.slice(start,end).map(({i,edges})=>({i,...searchSides(n,edges,prepare(n,edges,T),limit)}));
}
module.exports={searchSides,prepare,setup};
if(require.main===module){const [n,start,end,limit]=process.argv.slice(2).map(Number);console.log(JSON.stringify(setup(n)(start,end,limit)));}
