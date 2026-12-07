import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {affineZero} from './torsion-zero.mjs';
import {collarTerms} from './collar-expression.mjs';
import {chartPieces} from './cone.mjs';
import {second} from './second-step.mjs';
const expected=JSON.parse(readFileSync(new URL('uniform-receipt.json',import.meta.url),'utf8'));
let systems=0,visited=0,families=0,feasible=0;
for(const A of [1,3])for(let Q=0;Q<4;Q++)if(Q!==A)for(let k=0;k<3;k++)for(let h=0;h<4;h++){
 const v=affineZero(collarTerms(A,Q,h,k));systems++;visited+=v.nodes;families+=v.solutions.length;
 for(const F of v.solutions){const pieces=chartPieces(A,Q,F);if(pieces.length)feasible++;
 for(const u of pieces){const rel=(u.q-u.a+u.den)%u.den;
 const triangleOutside=(rel===u.den/6||rel===5*u.den/6)&&(u.kind==='point'||F[0].v[0]===F[1].v[0]);
 if(!u.mirror&&!triangleOutside)throw Error('unexpected extension');
 if(u.mirror==='one'&&k===1||u.mirror==='tau'&&k===0)throw Error('the opposite reference direction is pure');
 }}}
const endpoints=[1,3].flatMap(a=>[0,1,3].map(r=>second(a,r)));
deepStrictEqual({systems,visited,families,feasible,second:endpoints},expected);
const survivors=endpoints.flatMap(t=>t.F.map(f=>[t.a,t.r,f]));
deepStrictEqual(survivors,[[3,1,[{c:177147,v:[]},{c:0,v:[]}]]]);
console.log(JSON.stringify({systems,visited,families,feasible,thirdStepExceptions:survivors.length}));
