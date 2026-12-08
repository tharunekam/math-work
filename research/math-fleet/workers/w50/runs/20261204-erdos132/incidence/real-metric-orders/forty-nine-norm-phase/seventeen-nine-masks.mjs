import {readFileSync} from 'node:fs';
import {localGraph,fastPalettes} from './nine-hue-bitset.mjs';
const previous=JSON.parse(readFileSync(new URL('./eighteen-nine-masks.json',import.meta.url)));
const blocks={},hits=[];for(const key of ['123','124','125','134']){const U=Array.from(key,Number);blocks[key]=['ring','tangent'].map(mode=>{const z=fastPalettes(mode,[0,49],17,U);hits.push(...z.examples);return z.stats;});}
const P=previous.exceptional.palette;if(hits.length!==1||hits[0].palette.join()!==P.join())throw Error('unexpected 17-site chart');
const coordinate=z=>[z%7,(z/49|0)%7,(z%49/7|0),z/343|0],pack=([x,y,u,v])=>x+7*u+49*y+343*v;
const digit=z=>z%7+7*((z/49|0)%7),tangent=localGraph('tangent');
const rows=previous.exceptional.attrs.map(({step,starts,points})=>{
 const S=new Set(points),generated=new Set();for(const a of starts)for(let k=0;k<7;k++)generated.add(pack(coordinate(a).map((v,i)=>(v+k*coordinate(step)[i])%7)));
 if(generated.size!==21||S.size!==21||[...S].some(v=>!generated.has(v))||new Set(points.map(digit)).size!==21||!digit(step))throw Error('invalid three-coset cover');return S;});
let cliques=0,leastCodeCount=100;
fastPalettes('tangent',[0,0],17,[1,2,4],[P],(_,S)=>{if(rows.filter(r=>S.every(v=>r.has(v))).length!==1)throw Error('uncovered 17-clique');
 const counts=new Uint16Array(49);for(let i=0;i<S.length;i++)for(let j=0;j<i;j++)counts[tangent.table[S[i]][S[j]]]++;
 leastCodeCount=Math.min(leastCodeCount,...P.map(h=>counts[h]));cliques++;});
const integerGrid=[...new Set(Array.from({length:16},(_,i)=>(i%4)**2+(i/4|0)**2))].filter(x=>x>0).sort((a,b)=>a-b);
if(cliques!==31008||leastCodeCount!==9||integerGrid.length!==9)throw Error('17-site census');
console.log(JSON.stringify({blocks,cliques,leastCodeCount,integerGrid},null,2));
