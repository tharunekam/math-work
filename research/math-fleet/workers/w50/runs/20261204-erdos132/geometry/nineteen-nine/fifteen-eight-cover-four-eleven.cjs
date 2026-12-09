'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {decide}=require('./branch-endpoints.cjs');
const {makeGrade}=require('./seventeen-eight-shell.cjs');
const {paletteWitnesses}=require('./palette-witnesses.cjs');
const {diameterFanAngles}=require('./diameter-fan-angles.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {gram}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');
const T=nineQuartetTable(gram),graphs=graphOrbits(11,8,11);
const chosen=graphs.map((edges,i)=>({edges,i})).filter(v=>coverAtMost(v.edges,4)&&!coverAtMost(v.edges,3));
function deep(edges){
 const n=11,basic=makeGrade(n,edges,7,T,8,12),palette=paletteWitnesses(n,8,[[8,7],[12,8]]);
 const fan=diameterFanAngles(n,edges),angle=angleTest(n,7,false);
 return arg=>{let seed=arg.seed;for(;;){const r=basic({...arg,seed});if(!r.ok)return r;
  const p=fan(r.domains);if(!p.ok)return p;const h=palette(r.domains);if(!h.ok)return h;
  if(!p.changed&&!h.changed){const rule=angle(r.domains,r.circles);return rule?{ok:false,rule}:r;}seed=r.domains;}};
}
const unresolved=[];
for(let part=0;part<4;part++){
 const got=[];for(let k=part;k<chosen.length;k+=4){const {edges,i}=chosen[k],v=decide(11,edges,makeGrade(11,edges,7,T,8,12),16000);
  got.push({i,...v});if(v.frontier)unresolved.push({i,edges});}
 const locked=require('./fifteen-eight-cover-four-11-shard-'+part+'.json');
 if(JSON.stringify(locked)!==JSON.stringify(got))throw Error('standard grade '+part);
}
unresolved.sort((a,b)=>a.i-b.i);
const final=unresolved.map(({i,edges})=>({i,...decide(11,edges,deep(edges),50000)}));
if(final.some(x=>x.frontier)||JSON.stringify(final)!==JSON.stringify(require('./fifteen-eight-cover-four-11-deep.json')))throw Error('deep grade');
console.log('PASS',chosen.length,'eleven-endpoint four-cover diameter orbits');
