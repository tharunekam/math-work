import {readFileSync} from 'node:fs';
import {verify} from './rank23_positive_replay.mjs';

const relative = name => JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const result=relative('rank24-3411-x1810-independent.json');
const root=result.prefix.slice(0,12), winner=result.witness;
const stripe=Number(process.argv[2]??0), total=Number(process.argv[3]??4);
if (!Number.isInteger(stripe)||!Number.isInteger(total)||total<1||stripe<0||stripe>=total) {
  throw Error('Usage: node rank24_twelve_positive_replay.mjs STRIPE STRIPES');
}
const all=[];
for(let x=root.at(-1)+1;2662*x<3411*13**3;x++) {
  const row=[...root,x], seen=new Set();
  let good=true;
  for(let i=0;i<row.length&&good;i++) for(let j=i;j<row.length&&good;j++) {
    for(let k=j;k<row.length;k++) {
      const z=row[i]+row[j]+row[k];
      if(seen.has(z)) { good=false; break; }
      seen.add(z);
    }
  }
  if(good) all.push(x);
}
if(all.length!==429) throw Error('Unexpected root partition');
const inputs=all.filter((x,i)=>x!==1810&&i%total===stripe).reverse(), roots=[];
for(const x of inputs) {
  const r=verify(winner,13,[...root,x]);
  if(r.strictCompletions!==0||!r.nodes) throw Error('Invalid strict frontier');
  roots.push({x,nodes:r.nodes,frontier:r.strictFrontier});
}
console.log(JSON.stringify({root,price:[3411,2662],stripe,total,inputs,roots},null,2));
