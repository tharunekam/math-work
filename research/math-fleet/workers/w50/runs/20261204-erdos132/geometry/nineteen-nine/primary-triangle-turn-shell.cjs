'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs'),{decide}=require('./branch-endpoints.cjs'),{arbitraryPriority}=require('./primary-diameter-shell.cjs'),{gradeFor}=require('./primary-accelerated-base.cjs'),{allDiameterDirections}=require('./all-diameter-directions.cjs'),{symmetryOrder}=require('./eleven-seven-short-shells.cjs'),{inducedPalette}=require('./thirteen-secondary-endpoints.cjs'),{nineQuartetTable}=require('./small-secondary-endpoints.cjs'),{gram}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {diameterCone}=require('./positive-rank-cone.cjs');
const {angleConsistency}=require('./diameter-angular-consistency.cjs');
const {kalmanson}=require('./convex-common-length-gaps.cjs');
const {groupedDecide}=require('./grouped-primary-branch.cjs');
const {circlesGrade}=require('./circle-arc-rank-order.cjs');
const {rangeProp:fastRange}=require('./fast-range-prop.cjs');
const {wedgeOrders}=require('./diameter-wedge-orders.cjs'),{subsetSupport}=require('./primary-subset-color-support.cjs');
const {longColorNeighbors}=require('./primary-long-color-neighbors.cjs');
const {turnRankCone}=require('./convex-triangle-turn-cone.cjs');
function engine(n=13,E=11,allAnchors=false,cone=false,angles=false,lengths=false,groups=false,circular=false){const graphs=graphOrbits(n,9,E),table=nineQuartetTable(gram);function one(i,limit=24000){
 const edges=graphs[i],turn=turnRankCone(n),long=longColorNeighbors(n,edges),wedge=wedgeOrders(n,edges),support=subsetSupport(n,edges),base=gradeFor(n,edges,table,fastRange),order=arbitraryPriority(n,edges),angle=allDiameterDirections(n,edges,9,allAnchors),gap=cone?diameterCone(angle.forms):null,consistent=angles?angleConsistency(n,edges):null,monge=lengths?kalmanson(n):null,arc=circular?circlesGrade(n):null,sym=symmetryOrder(n,edges,order);
 function grade(arg){let seed=arg.seed;for(;;){const q=base({...arg,seed});if(!q.ok)return q;const dir=angle(q.domains);if(!dir.ok)return dir;const s=sym(q.domains);if(!s.ok)return s;const l=monge?monge(q.domains):{ok:true,changed:false};if(!l.ok)return l;const a=arc?arc(q.domains,q.circles):{ok:true,changed:false};if(!a.ok)return a;const h=support(q.domains);if(!h.ok)return h;const y=wedge(q.domains);if(!y.ok)return y;const z=long(q.domains);if(!z.ok)return z;if(dir.changed||s.changed||l.changed||a.changed||h.changed||y.changed||z.changed){seed=q.domains;continue;}if(consistent&&!consistent(q.domains))return {ok:false,rule:'additive-diameter-angles'};if(gap&&!gap(q.domains))return {ok:false,rule:'common-diameter-rank-gaps'};const p=inducedPalette(n,q.domains,511,9,11,8);if(!p.ok)return p;const fixed=q.domains.reduce((v,m)=>v+Number((m&(m-1))===0),0);if(fixed>=q.domains.length-10&&!turn(q.domains,q.circles))return {ok:false,rule:'common-triangle-turns'};return q;}}
 return {i,diameters:edges.length,...(groups?groupedDecide:decide)(n,edges,grade,limit,order)};
 }return {graphs,one};}
module.exports={engine};
if(require.main===module){const [n=13,part=0,parts=1,limit=24000]=process.argv.slice(2).map(Number),g=engine(n),rows=[];for(let i=part;i<g.graphs.length;i+=parts)rows.push(g.one(i,limit));console.log(JSON.stringify(rows));}