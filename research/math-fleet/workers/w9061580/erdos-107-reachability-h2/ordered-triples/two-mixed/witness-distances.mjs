import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
function mixedDistance(n,table){
 const O=Array.from({length:n**2},()=>new Uint8Array(n)),pair=(a,b)=>a*n+b;
 let k=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)O[pair(a,b)][c]=Number(table[k++]);if(k!==table.length)throw Error('signature length');
 const rows=()=>Array.from({length:n},()=>new Set),pos3=rows(),neg3=rows(),neg4=rows(),seeds=new Set,goals=new Set;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){const positive=O[pair(a,b)][c]===1;
  (positive?pos3:neg3)[a].add(pair(b,c));for(let d=c+1;d<n;d++){if(positive&&O[pair(b,c)][d])goals.add(pair(c,d));if(positive||O[pair(b,c)][d])continue;neg4[a].add(pair(c,d));for(let e=d+1;e<n;e++)if(!O[pair(c,d)][e])seeds.add(pair(d,e));}}
 let current=seeds,all=new Set(seeds);for(let depth=0;depth<4;depth++){for(const p of current)if(goals.has(p))return depth;
  const active=new Set;for(let a=0;a<n;a++){if([...pos3[a]].some(x=>current.has(x)))for(const p of neg3[a])active.add(p);let marked=false;for(let b=a+1;b<n;b++)if(current.has(pair(a,b))){marked=true;break}if(marked)for(const p of neg4[a])active.add(p)}
  current=new Set([...active].filter(x=>!all.has(x)));for(const x of current)all.add(x);}
 return null;
}
const rows=JSON.parse(readFileSync(new URL('../fifteen.json',import.meta.url),'utf8'));
const counts=[0,0,0];
for(const row of rows){if(row[1])continue;const d=mixedDistance(15,row[4]);assert.ok(Number.isInteger(d)&&d>=0&&d<=2);counts[d]++;}
assert.deepEqual(counts,[637,173,63]);
assert.equal(mixedDistance(15,rows.find(r=>r[0]===549)[4]),2);
console.log(JSON.stringify({counts,exactlyTwoExample:549}));
