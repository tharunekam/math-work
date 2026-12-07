import fs from 'node:fs';
import {enumerateRectangles} from './exact_rectangles.mjs';
import {enumerateUnbalanced} from './unbalanced_oblong.mjs';
const reps=JSON.parse(fs.readFileSync('topology-representatives.json','utf8')).map((x,i)=>[i,x]).filter(([i,v])=>v[4].length<=19);
const parents=[109,115,116,117,118,119,120,121,122,139,140,141,142,152,164,165];
const wanted=new Set(parents);
let matched=0,cases=0,balanced=0;
for(const [id,v] of reps.filter((_,j)=>j%3===0)){
 const s=v[3],poses=v[4].map(r=>r.slice(1)),raw=new Set(),hit=new Set();
 const collect={has(t){return raw.has(t);},add(t){raw.add(t);}};
 const out=enumerateUnbalanced(poses,s,109,165,collect,1000000);
 if(out.balanced){balanced++;continue;}
 if(out.candidates.some((x,j)=>x!==out.examined[j]))throw Error('bounded comparison '+id);
 const direct={
  has(){return false;},
  add(dim,label,tiles){const k=Math.min(...dim.split(',').map(Number)),word=tiles.reduce((s,r)=>s|(1n<<BigInt(r[0]-1)),0n);hit.add(k+','+word.toString(16));}
 };
 const expected=enumerateRectangles(poses,s,parents.flatMap(k=>[[k,k+1],[k+1,k]]),direct,1000000);
 if(expected.rows.some(r=>r[1]!==r[2]))throw Error('bounded direct comparison');
 const keep=new Set([...raw].filter(q=>wanted.has(+q.split(',')[0])));
 if(keep.size!==hit.size||[...keep].some(q=>!hit.has(q)))throw Error('rule mismatch '+id+' '+keep.size+' '+hit.size);
 matched+=keep.size;cases++;
}
console.log(JSON.stringify({unbalanced:cumulative(cases),balanced,verifiedWithFixedTarget:matched}));
function cumulative(n){return n;}
