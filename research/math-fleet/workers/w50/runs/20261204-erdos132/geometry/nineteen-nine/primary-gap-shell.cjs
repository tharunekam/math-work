'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs'),{decide}=require('./primary-ranked-survivors.cjs'),{arbitraryPriority}=require('./primary-diameter-shell.cjs'),{gradeFor}=require('./primary-accelerated-base.cjs'),{allDiameterDirections}=require('./all-diameter-directions.cjs'),{symmetryOrder}=require('./eleven-seven-short-shells.cjs'),{inducedPalette}=require('./thirteen-secondary-endpoints.cjs'),{nineQuartetTable}=require('./small-secondary-endpoints.cjs'),{gram}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {diameterCone}=require('./positive-rank-cone.cjs');
const {angleConsistency}=require('./diameter-angular-consistency.cjs');
const {kalmanson}=require('./convex-common-length-gaps.cjs');
const {groupedDecide}=require('./grouped-primary-branch.cjs');
const {circlesGrade}=require('./circle-arc-rank-order.cjs');
const {rangeProp:fastRange}=require('./fast-range-prop.cjs');
const {boundedQuartets}=require('./nine-rank-quartet-gap-chart.cjs');
function upperStep(edges){const P=edges.map(([a,b],i)=>edges.flatMap(([c,e],j)=>i===j||[a,b].some(x=>[c,e].some(y=>x===y||edges.some(p=>p.includes(x)&&p.includes(y))))?[]:[j]));let best=1;function go(v,n){if(n>best)best=n;for(let h=0;h<v.length;h++){if(n+v.length-h<=best)return;go(v.slice(h+1).filter(j=>P[v[h]].includes(j)),n+1);}}go(edges.map((_,i)=>i),0);return best>=6?13:best===5?9:best===4?5:best===3?2:P.some(r=>r.length>=2)?1:0;}
function engine(n=13,E=11,allAnchors=false,cone=false,angles=false,lengths=false,groups=false,circular=false){const graphs=graphOrbits(n,9,E),flat=nineQuartetTable(gram),tabs=new Map();if(n!==12&&n!==13)throw Error('12 or 13 endpoints required');function prepare(i){
 const edges=graphs[i],step=upperStep(edges);if(!tabs.has(step))tabs.set(step,step?boundedQuartets(flat,n===12?13:16,step).table:flat);const base=gradeFor(n,edges,tabs.get(step),fastRange),order=arbitraryPriority(n,edges),angle=allDiameterDirections(n,edges,9,allAnchors),gap=cone?diameterCone(angle.forms):null,consistent=angles?angleConsistency(n,edges):null,monge=lengths?kalmanson(n):null,arc=circular?circlesGrade(n):null,sym=symmetryOrder(n,edges,order);
 function grade(arg){let seed=arg.seed;for(;;){const q=base({...arg,seed});if(!q.ok)return q;const dir=angle(q.domains);if(!dir.ok)return dir;const s=sym(q.domains);if(!s.ok)return s;const l=monge?monge(q.domains):{ok:true,changed:false};if(!l.ok)return l;const a=arc?arc(q.domains,q.circles):{ok:true,changed:false};if(!a.ok)return a;if(dir.changed||s.changed||l.changed||a.changed){seed=q.domains;continue;}if(consistent&&!consistent(q.domains))return {ok:false,rule:'additive-diameter-angles'};if(gap&&!gap(q.domains))return {ok:false,rule:'common-diameter-rank-gaps'};const p=inducedPalette(n,q.domains,511,9,11,8);return p.ok?q:p;}}
 return {edges,grade,order};}
 function one(i,limit=24000){const {edges,grade,order}=prepare(i);return {i,diameters:edges.length,...(groups?groupedDecide:decide)(n,edges,grade,limit,order)};}
 return {graphs,one,prepare};}
module.exports={engine,upperStep};
if(require.main===module){const [n=13,part=0,parts=1,limit=24000]=process.argv.slice(2).map(Number),g=engine(n),rows=[];for(let i=part;i<g.graphs.length;i+=parts)rows.push(g.one(i,limit));console.log(JSON.stringify(rows));}