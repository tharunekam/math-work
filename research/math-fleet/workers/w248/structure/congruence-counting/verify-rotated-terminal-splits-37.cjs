'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
const {sources}=require('./verify-rotated-split-distance-36.cjs');
const {reduce}=require('./threshold-bounded-split.cjs');
const {sieve}=require('./opposite-terminal-population-sieve.cjs');
const {physical}=require('./literal-rotated-split-1663.cjs');
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),hash=x=>crypto.createHash('sha256').update(x).digest('hex');
function collect(raw){
 const bytes=fs.readFileSync(raw),v=JSON.parse(bytes),chunks=[],left=[],arch=require('./rotated-cusp-census-through-37.json').receipts.find(z=>z.radius===37);
 if(hash(bytes)!==arch.sha256||v.byLevel.length!==arch.levels)throw Error('raw integral census');
 for(let start=0;start<v.byLevel.length;start+=1000){const end=Math.min(start+1000,v.byLevel.length),z=reduce(v,start,end,33);
  if(z.rows.length!==end-start)throw Error('range');
  for(const r of z.rows)for(const t of r.left)left.push([r.n,t]);
  chunks.push({start,end,totals:z.totals,sha256:hash(JSON.stringify(z)+'\n')});}
 return {chunks,left};
}
function verify(raw=null){
 const v=require('./rotated-terminal-splits-37-reductions.json'),circle=require('./rotated-terminal-splits-37-circle.json'),old=sources(__dirname);
 if(raw&&!eq(v,collect(raw)))throw Error('full reduction replay');
 let last=0;const totals={physical:0,prior:0,volume:0,frame:0,left:0};
 for(const z of v.chunks){if(z.start!==last||z.end!==Math.min(last+1000,14425)||!(/^[0-9a-f]{64}$/).test(z.sha256))throw Error('level interval');
  for(const k of Object.keys(totals))totals[k]+=z.totals[k];last=z.end;}
 if(last!==14425||!eq(totals,{physical:629086,prior:65397,volume:53,frame:562761,left:875})||v.left.length!==875||new Set(v.left.map(a=>JSON.stringify(a))).size!==875)throw Error('census totals');
 const fresh=v.left.filter(([n,t])=>!old.has(n+','+t[0])&&!old.has(n+','+t[1])),sets=new Map();
 for(const [n,t] of fresh){if(!sets.has(n))sets.set(n,new Set());sets.get(n).add(t[0]);sets.get(n).add(t[1]);}
 const queries=[...sets].map(([n,ks])=>({n,ks:[...ks].sort((a,b)=>a-b)}));
 if(fresh.length!==9||circle.L!==52||circle.threshold!==1000000000||!eq(queries,circle.details.map(z=>({n:z.n,ks:z.rows.map(r=>r[0])}))))throw Error('last signed circle');
 if(raw&&!eq(circle,sieve(queries,52,1000000000)))throw Error('circle replay');
 const excluded=new Set();for(const z of circle.details)for(const [k,t,o] of z.rows)if(t==='mixed'&&o<=k||t==='diameter'&&o.length&&o.every(a=>a[1]==='diameter'&&a[3]>a[0]))excluded.add(z.n+','+k);
 const left=fresh.filter(([n,t])=>!excluded.has(n+','+t[0])&&!excluded.has(n+','+t[1]));
 if(!eq(left,[[1663,[50,50,1,37]]]))throw Error('unique case');
 const level=require('./all-opposite-terminal-splits-50.json').levels.find(z=>z.n===1663);
 if(!eq([level.D,level.terminal,level.preceding,level.splits],[52,30,552,[50]]))throw Error('true signed level');
 const meet=require('./literal-rotated-split-1663.json');if(!eq(meet,physical(1663,50,37))||meet.outputs.some(o=>o.distance!==37||o.words!=='6144'))throw Error('physical word counts');
 return {totals,oldSignedRows:866,newRows:fresh.length,unique:left[0],originalTerminal:level.terminal,originalPreceding:level.preceding,wordsPerSign:meet.outputs[0].words};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv[2]||null)));module.exports={verify,collect};
