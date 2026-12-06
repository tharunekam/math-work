// Execute with Node.js 20 or later from this directory. Uses one worker.
import {readFileSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
const base=new URL('.',import.meta.url);
const data=JSON.parse(readFileSync(new URL('twentyone-complete-nine.json',base),'utf8'));
const verifier=fileURLToPath(new URL('verify_twentyone_prescribed_ten.mjs',base));
function legal(row) {
  const seen=new Set();
  for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const v=row[i]+row[j]+row[k];if(seen.has(v))return false;seen.add(v);
  }
  return true;
}
const [p,q]=data.price,starts=[];
for(let x=data.prefix.at(-1)+1;q*x<p*1000;x++)if(legal([...data.prefix,x]))starts.push(x);
if(JSON.stringify(starts)!==JSON.stringify(data.fibers.map(r=>r.x)))throw Error('tenth-rank coverage');
let nodes=0,subtrees=0;
for(const r of data.fibers){
  const z=JSON.parse(execFileSync(process.execPath,[verifier,String(r.x)],{encoding:'utf8'}));
  if(z.cheaper_completions!==0||z.visited_below_rank12!==r.total||z.strict_rank12_subtrees!==r.count)throw Error('fiber '+r.x);
  nodes+=r.total;subtrees+=r.count;
}
if(nodes!==data.nodesVisited||subtrees!==data.strictTwelfthRankSubtrees)throw Error('aggregate');
console.log(JSON.stringify({price:data.price,strictCompletions:0,tenthEntries:starts.length,nodes,subtrees}));
