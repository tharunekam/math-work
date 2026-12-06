import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';

function coverage(files, best) {
  const root=best.slice(0,11);
  function valid(r) {
    const seen=new Set();
    for (let i=0;i<r.length;++i) for (let j=i;j<r.length;++j) for(let k=j;k<r.length;++k) {
      const sum=r[i]+r[j]+r[k]; if(seen.has(sum))return false; seen.add(sum);
    }
    return true;
  }
  if(!valid(best)||best.length!==23||!best.every((a,i)=>i===0||best[i-1]<a))throw Error('invalid witness');
  let p=0,q=1;
  best.forEach((a,i)=>{if(a*q>p*(i+1)**3){p=a;q=(i+1)**3;}});
  const gcd=(a,b)=>b?gcd(b,a%b):a, div=gcd(p,q);p/=div;q/=div;
  const eligible=[];
  for(let x=root.at(-1)+1;x*q<p*12**3;++x)if(valid([...root,x]))eligible.push(x);
  const records=new Map();
  function add(x,n,price,receipt) {
    if(!Number.isSafeInteger(x)||!Number.isSafeInteger(n)||n<0||!Array.isArray(price)||price.length!==2||price[1]<=0)throw Error('malformed receipt '+receipt);
    if(price[0]*q < p*price[1])return;
    if(!records.has(x)||records.get(x).nodes>n)records.set(x,{x,nodes:n,cutoff:price,receipt});
  }
  for(const [file,j] of Object.entries(files)){
    if(Array.isArray(j.subtrees)||Array.isArray(j.rows)) {
      if(j.root.join(',')!==root.join(','))throw Error('wrong root '+file);
      if(j.subtrees)for(const [x,n,complete,cut] of j.subtrees){if(complete)add(x,n,cut,file);}
      if(j.rows)for(const r of j.rows)add(r.x,r.nodes,r.cap,r.receipt??file);
    } else if(j.prefixLength===12 && j.strictCompletions===0) {
      const w=j.witness;if(!w||w.slice(0,11).join(',')!==root.join(','))throw Error('wrong independent witness '+file);
      add(w[11],j.nodes,[j.numerator,j.denominator],file);
    }
  }
  const closed=eligible.filter(x=>records.has(x)).map(x=>records.get(x));
  const unresolved=eligible.filter(x=>!records.has(x));
  return {root,witness:best,price:[p,q],strictUpperTwelfth:Math.floor((p*12**3-1)/q),
    eligible:eligible.length,closed:closed.length,unresolved:unresolved.length,
    visitsInSelectedReceipts:closed.reduce((s,a)=>s+a.nodes,0),unresolvedTwelfths:unresolved,closedTwelfths:closed};
}

const defaultReport = 'rank23-eleven-6050-coverage.json';
const path='research/lefttosolve/Erdos41.erdos_41/';
const cwd=fileURLToPath(new URL('.',import.meta.url));
const git=(args)=>execFileSync('git',args,{cwd,encoding:'utf8',maxBuffer:16*1024*1024});
const legacySources=[
  "rank23-eleven-shard-0.json",
  "rank23-eleven-shard-1.json",
  "rank23-eleven-shard-2.json",
  "rank23-eleven-shard-3.json",
  "twentythree-complete-eleven-late.json",
  "twentythree-eleven-1500-slab.json",
  "twentythree-eleven-1550-slab.json",
  "twentythree-eleven-1600-slab.json",
  "twentythree-eleven-1650-slab.json",
  "twentythree-eleven-1700-slab.json",
  "twentythree-eleven-1750-slab.json",
  "twentythree-eleven-1790-slab.json",
  "twentythree-eleven-1830-slab.json",
  "twentythree-1590-independent.json",
  "twentythree-1645-independent.json",
  "twentythree-1647-complete.json"
];
const readAt = (revision, file) =>
  JSON.parse(git(['show', revision + ':' + path + file]));
const argument = process.argv[2] ?? defaultReport;
const snapshot = argument.endsWith('.json') ? readAt('HEAD', argument) : null;
const source = snapshot?.source ?? argument;
const witnessFile = process.argv[3] ?? snapshot?.witnessFile ?? 'twentythree-1590-independent.json';
const sources = snapshot?.sources ?? legacySources;
const files = Object.fromEntries(sources.map(file => [file, readAt(source, file)]));
const witnessReceipt = readAt(source, witnessFile);
const result = coverage(files, witnessReceipt.witness ?? witnessReceipt.best);
if (snapshot) {
  for (const key of Object.keys(result)) {
    if (JSON.stringify(result[key]) !== JSON.stringify(snapshot[key])) {
      throw Error('snapshot mismatch in ' + key);
    }
  }
}
console.log(JSON.stringify({source, witnessFile, sources, ...result}, null, 2));
