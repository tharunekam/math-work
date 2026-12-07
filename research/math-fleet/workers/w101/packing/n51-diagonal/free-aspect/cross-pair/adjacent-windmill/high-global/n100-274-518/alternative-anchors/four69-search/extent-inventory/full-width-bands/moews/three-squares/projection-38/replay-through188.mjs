import {readFileSync} from 'node:fs';
import {projectionEngine,boundaryRoots,realizeProjection} from './cached-event-projection.mjs';
import {cornersPossible} from './corner-consistency.mjs';
const receipt=JSON.parse(readFileSync(new URL('through188.json',import.meta.url),'utf8'));
for(const record of receipt.cases)for(const expected of record.rows){const L=record.labels,S=expected.side;if(Math.max(...L)+1>=S)throw Error('opposite-wall hypothesis');
 function visit(groups,pre,cap){const g=projectionEngine(S,S,L,pre),memo=new Set(),later=[];let count=0,nodes=0,projects=0;function run(root){const r=g.run(root,cap,{memo,optional:true,accept:t=>{const x=realizeProjection(S,L,t);if(x.answer||x.limited)throw Error('new placement candidate');return false;}});count++;nodes+=r.nodes;projects+=r.projections;if(r.status!=='exhausted')later.push(root.slice());}
 if(groups===null)boundaryRoots(S,S,L,run);else groups.forEach(run);return {count,nodes,projects,later};}
 const a=visit(null,72,1300),b=visit(a.later,88,120000);
 if(a.count!==expected.roots||a.nodes!==expected.states||a.projects!==expected.firstProjections||b.nodes!==expected.deepStates||b.projects!==expected.deepProjections||JSON.stringify(b.later)!==JSON.stringify(expected.retained))throw Error('edge-bank replay '+S);
 if(cornersPossible(b.later).length!==0)throw Error('admissible frame '+S);
 console.log(record.sourceMask,S,a.count,b.later.length);}
