import {population32} from '../../frontier.mjs';
import {cap23} from '../mixed.mjs';
import {negativeContexts,projectedEdges,cutFar} from './negative-cuts.mjs';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
function shifted(m,_,p){return p>=32||p<=-32?0:p<0?m<<-p:m>>>p;}
function farHoles(m){let holes=0;for(let d=1;d<=14;d++)holes|=shifted(m,0,22-d)&shifted(m,0,22-2*d)&shifted(m,0,22-3*d);return holes&((1<<23)-1);}
export function coverGoal(rows,need,cap,global){
 const mask=(1<<23)-1,cache=new Map(),cores=[],index=new Map(),targets=rows.filter(r=>r[2]===need).map(r=>r[0]);
 const fullfar=[];for(let x=1;x<=mask;x++)if(population32(x)===need&&cap[x]===need)fullfar.push(x);
 const dglobal=projectedEdges(),signatures=fullfar.map(u=>{const constrained=[0,[],[]];for(const [n,f] of dglobal){if((u&f)!==f)continue;const k=population32(n);if(k===1)constrained[0]|=n;else constrained[k-1].push(n);}return constrained;});
 function example(m){
  if(cache.has(m))return cache.get(m);
  const av=mask&~farHoles(m);
  if(cap[av]<need){cache.set(m,0);return 0;}
  let w=0;
  for(let j=0;j<fullfar.length;j++){
   const u=fullfar[j],s=signatures[j];if((av&u)!==u||(s[0]&m))continue;
   if(s[1].some(x=>(x&m)===x)||s[2].some(x=>(x&m)===x))continue;w=u;break;
  }
  cache.set(m,w);return w;
 }
 function physical(m,u){let w=BigInt(m)|(BigInt(u)<<22n);if(population32(u)!==need)return false;for(let d=1n;d<=14n;d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))return false;return true;}
 let sumRows=0,maxRows=0,sumCalls=0,capExits=0,coreZero=0,sites=0;const coreSizes={};
 for(const t of targets){
  let found=false;for(let m=t;;m=(m-1)&t){if(index.has(m)){found=true;break;}if(!m)break;}
  if(found)continue;
  let c=t;const erasures=[];
  for(let x=t;x;x&=x-1){const b=x&-x,w=example(c^b);if(!w)c^=b;else erasures.push([b,w]);}
  for(const [b,w] of erasures)if(!physical(c^b,w))throw Error('false erasure');
  const av=mask&~farHoles(c);const r=cutFar(c,av,need,cap,global);
  if(example(c)!==0)throw Error('false cut');
  if(!r.states)coreZero++;
  sumRows+=r.states;maxRows=Math.max(maxRows,r.states);sumCalls+=r.calls;capExits+=r.misses;
  coreSizes[population32(c)]=(coreSizes[population32(c)]||0)+1;
  sites+=erasures.length;index.set(c,cores.length);cores.push([c,...erasures.map(x=>x[1])]);
 }
 const assignments=new Uint32Array(cores.length);let visits=0;
 for(const t of targets){let matched=false;for(let m=t;;m=(m-1)&t){visits++;const i=index.get(m);if(i!==undefined){assignments[i]++;matched=true;break;}if(!m)break;}if(!matched)throw Error('uncovered negative target');}
 return {need,near_size:20-need,near_masks:targets.length,acceptable_far_masks:fullfar.length,irreducible:cores.length,
  sizes:coreSizes,erasure_witnesses:sites,cache_entries:cache.size,zero_branch_cores:coreZero,
  omission_states:sumRows,max_omission_states:maxRows,recursion_calls:sumCalls,capacity_exits:capExits,
  subset_lookups_replay:visits,min_cover:Math.min(...assignments),max_cover:Math.max(...assignments),cores};
}
export function encode(cores){const bytes=[];for(const row of cores){for(const x of row)bytes.push(x&255,(x>>>8)&255,x>>>16);}return Uint8Array.from(bytes);}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const {decodeFootprint}=await import(pathToFileURL(process.argv[2]).href);
 const fp=decodeFootprint(Buffer.from(readFileSync(process.argv[3],'utf8').trim(),'base64'));
 const cap=cap23(),rows=negativeContexts(fp.yes,cap,true).rows,global=projectedEdges();
 for(const n of (process.argv[4]?[Number(process.argv[4])]:[14,13,12,11])){
  const {cores,...report}=coverGoal(rows,n,cap,global);
  const expected=Buffer.from(readFileSync(new URL('cores-'+n+'.b64',import.meta.url),'utf8').trim(),'base64');
  if(!expected.equals(Buffer.from(encode(cores))))throw Error('dictionary mismatch for '+n);
  console.log(JSON.stringify(report));}}
