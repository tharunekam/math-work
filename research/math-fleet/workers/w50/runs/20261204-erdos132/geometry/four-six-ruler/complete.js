'use strict';
const bank=require('./observer-bank.js'),seed=require('./double-seed-projection.js'),real=require('./double-real.js'),lowAtoms=require('./low-atoms.js'),cross=require('./low-intersections.js'),lowReal=require('./low-real.js'),exact=require('./low-exact.js'),slices=require('./low-slice.js');
const tag=i=>String(i).padStart(4,'0');
function assemble(doubles,lows,atomCount,slice,inputs){
 if(atomCount!==592||slice.length!==2||slice.some(q=>q.maximumUnsigned>=6||q.hits.length))throw Error('missing six-observer generic bound');
 function start(data,expected){let n=0;for(const q of data){if(q.start!==n||q.end<=n)throw Error('missing ordered shard');n=q.end;}if(n!==expected)throw Error('missing final shard');}
 start(doubles.map(z=>z.physical),1515);start(lows.map(z=>z.physical),7413);
 const sum=(a,f)=>a.reduce((n,z)=>n+f(z),0),max=(a,f)=>Math.max(...a.map(f));
 for(const z of doubles){if(z.project.start!==z.physical.start||z.project.end!==z.physical.end||z.project.pairs!==1515||z.project.rows.some(q=>q.c.length)||z.physical.hits.length)throw Error('unresolved double-seed chart');}
 for(const z of lows){if(z.project.start!==z.physical.start||z.project.end!==z.physical.end||z.exact.start!==z.physical.start||z.exact.end!==z.physical.end||z.project.pairs!==7413||z.exact.initial!==z.physical.hits.length||z.exact.result.length)throw Error('unresolved low-observer crossing');}
 return {pins:4,oldSquaredDistances:6,maximumTotalDistances:8,excludedOrderAtLeast:17,unsignedNeeded:7,observerBank:264,
  twoFresh:{pairOrbits:1515,correspondences:sum(doubles,z=>z.project.rows.length),realProducts:sum(doubles,z=>z.physical.stats.products),matchingSeedPairs:sum(doubles,z=>z.physical.stats.feasible),unresolved:0},
  sixLow:{lowEquations:inputs,curveAtoms:atomCount,genericProjectionPackets:slice.map(q=>q.profiles),maximumOnGenericCurves:max(slice,q=>q.maximumUnsigned),curvePairOrbits:7413,finiteProjections:sum(lows,z=>z.project.rows.length),realProducts:sum(lows,z=>z.physical.stats.products),compatibleCurveIntersections:sum(lows,z=>z.physical.stats.commonRoot),exactRootPackets:sum(lows,z=>z.exact.initial),largestExactLowPool:max(lows,z=>z.exact.maxLow),unresolved:0}};
}
function run(recompute=false){
 const R=real.realBank(),src=bank.bank(),atoms=recompute?lowAtoms.receipt():require('./low-atoms.json'),ctx=lowReal.prep(atoms),g=recompute?cross.setup(atoms):null,
  cached=new Map(),a=[],b=[],s=recompute?[slices.low(false,6),slices.low(true,6)]:require('./six-low-slices.json');
 for(let i=0;i<1515;i+=100){const t=tag(i),p=recompute?seed.batch(i,100):require('./double-proj-'+t+'.json'),v=recompute?real.batch(src,p,R):require('./double-real-'+t+'.json');a.push({project:p,physical:v});}
 for(let i=0;i<7413;i+=300){const t=tag(i),p=recompute?cross.batch(g,i,300):require('./low-cross-'+t+'.json'),v=recompute?lowReal.batch(ctx,p,R):require('./low-real-'+t+'.json'),x=recompute?exact.grade(ctx,p,v,R,cached):require('./low-exact-'+t+'.json');b.push({project:p,physical:v,exact:x});}
 return assemble(a,b,atoms.atoms.length,s,atoms.input);
}
if(require.main===module)console.log(JSON.stringify(run(process.argv.includes('--recompute')),null,2));
module.exports={assemble,run};