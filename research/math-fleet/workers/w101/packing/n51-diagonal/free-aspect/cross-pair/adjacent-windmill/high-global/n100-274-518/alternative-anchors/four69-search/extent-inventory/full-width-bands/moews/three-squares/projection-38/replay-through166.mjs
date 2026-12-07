import {readFileSync} from 'node:fs';
import {projectionEngine,boundaryRoots,realizeProjection} from './cached-event-projection.mjs';
import {projectionEngine as originalProjection} from '../projection-34/event-projection.mjs';
const receipt=JSON.parse(readFileSync(new URL('through166.json',import.meta.url),'utf8'));
for(const row of receipt.cases){
 const a=row.labels;
 function check(S,pre,cap,rootBank,memoized){
  const labels=a.filter(k=>k+1<=S),factory=(pre===86||pre===96)?originalProjection:projectionEngine,engine=factory(S,S,labels,Math.min(S,pre)),memo=memoized?new Set():undefined;
  let roots=0,nodes=0,projections=0; const deferred=[];
  function solve(root){const r=engine.run(root,cap,{optional:true,memo,accept:trace=>{
   const x=realizeProjection(S,labels,trace);if(x.answer||x.limited)throw Error('inspect transverse result at '+S+': '+JSON.stringify(x));return false;}});
   roots++;nodes+=r.nodes;projections+=r.projections;if(r.status!=='exhausted')deferred.push(root.slice());}
  if(rootBank===null)boundaryRoots(S,S,labels,solve);else rootBank.forEach(solve);return{roots,nodes,projections,deferred};}
 for(let S=2;S<=166;S+=2){
  const upper=S>=146,mid=S===144;
  const first=check(S,upper?72:mid?96:86,upper?1300:mid?900:10000,null,upper);
  const expected=upper?row.upper.find(r=>r[0]===S):mid?[144,...row.side144]:row.low.find(r=>r[0]===S);
  if(first.roots!==expected[1]||first.deferred.length!==expected[3])throw Error('initial bank mismatch at '+S);
  if(first.deferred.length){const deeper=check(S,upper?88:mid?96:90,upper?120000:mid?150000:300000,first.deferred,!mid);
   if(S===166){if(JSON.stringify(deeper.deferred)!=='[[61,62]]')throw Error('166 residual mismatch');}
   else if(deeper.deferred.length)throw Error('unresolved '+S);}
 }
 const labels=a.filter(k=>k!==82&&k!==83&&k<=83),g=projectionEngine(166,83,labels,94),memo=new Set();let roots=0,states=0;
 boundaryRoots(166,83,labels,root=>{const z=g.run(root,150000,{optional:true,memo});if(z.status!=='exhausted')throw Error('orthogonal 83 band');roots++;states+=z.nodes;});
 if(roots!==row.orthogonalHalf.roots||states!==row.orthogonalHalf.states)throw Error('half-band census mismatch');
 console.log('All even sides 2 through 166 exhausted for',row.sourceMask);
}