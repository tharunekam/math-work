import {independentStripProjection,projectionEngine,boundaryRoots,realizeProjection,screenPrefix} from './event-projection.mjs';
import {readFileSync} from 'node:fs';
const root=new URL('.',import.meta.url);
const row=name=>JSON.parse(readFileSync(new URL(name,root),'utf8'));
const data=row('optional-square-exclusion.json'), L=data.labels;
const compare=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const nearby=row('nearby-coordinate-boards.json');
for(const {width,height,tiles} of nearby.boards){
 if(!compare(tiles.map(t=>t[0]).sort((a,b)=>a-b),L))throw Error('missing residual label');
 const occupancy=new Uint8Array(width*height);let count=0;
 for(const [k,x,y,w,h]of tiles){if(Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>width||y+h>height)throw Error('bounds or orientation');
 for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++){if(occupancy[j*width+i]++)throw Error('overlap');count++;}}
 if(count!==376**2)throw Error('residual area');}
const s=independentStripProjection(L,188),summary=[];
for(let side=16;side<=188;side+=2){const got=s.solve(side); const expected=data.evenSidesTo188.chronological.find(a=>a.side===side);
 if(JSON.stringify(got)!==JSON.stringify(expected))throw Error('independent mismatch '+side);summary.push(got);}
const control=data.positiveControl,controlLabels=control.coordinates.map(t=>t[0]).sort((a,b)=>a-b);
if(independentStripProjection(controlLabels,16).solve(16).solutions!==8)throw Error('16-square control');
const area=(a)=>a*a,triples=[];for(let a=2;a<376;a+=2)for(let b=a;area(a)+area(b)<area(376);b+=2){const c=Math.sqrt(area(376)-area(a)-area(b));if(c>=b&&Number.isInteger(c)&&c%2===0)triples.push([a,b,c]);}
if(JSON.stringify(triples)!==JSON.stringify(data.evenThreeSquareSums))throw Error('three-square area alternatives');
for(let a=2;a<376;a+=2){const b=Math.sqrt(area(376)-area(a));if(Number.isInteger(b)&&b%2===0)throw Error('two-square area');}
console.log('optional squares exhausted',summary.length,summary.reduce((s,r)=>s+r.roots,0),summary.reduce((s,r)=>s+r.states,0));
if(process.argv.includes('--full-prefix')){let state={K:0,paths:[0]};const audit=row('fixed-376-search.json'),g=projectionEngine(376,376,L,150);for(const expected of audit.prefixes){
 state=screenPrefix(376,376,L,expected.K,state.K,state.paths,g,expected.K===8?7000:3000);
 for(const key of ['checked','open','limited','states','keptCompletions'])if(state[key]!==expected[key])throw Error('prefix mismatch '+expected.K+' '+key);}
 const finalEngine=projectionEngine(376,376,L,160),survivors=[];boundaryRoots(376,376,L,root=>{const a=finalEngine.run(root,2400,{accept:t=>{const v=realizeProjection(376,L,t,3000000);return v.limited||!!v.answer;}});if(a.status!=='exhausted')survivors.push(root.slice());},state.K,state.paths);
 if(JSON.stringify(survivors)!==JSON.stringify(row('376-boundaries.json')))throw Error('survivor mismatch');console.log('bounded exact search',survivors.length);}
