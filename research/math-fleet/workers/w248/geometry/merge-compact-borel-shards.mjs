import assert from "node:assert/strict";
import path from "node:path";import fs from "node:fs";
import {projectiveRows,finiteDirections} from "./borel-chart-kernel.mjs";
import {finishTail} from "./merge-borel-tail-shards.mjs";

function decodeKeys(s,add){
 const table="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 let acc=0,bits=0,partial=0,place=1,prev=0;
 function take(b){partial+=(b&127)*place;if(b&128){place*=128;if(place>2**49)throw Error("oversized key");}
  else{if(partial<=0)throw Error("nonpositive delta");prev+=partial;add(prev);partial=0;place=1;}}
 for(const ch of s){if(ch==="=")break;const value=table.indexOf(ch);if(value<0)throw Error("bad base64");acc=64*acc+value;bits+=6;
  if(bits>=8){bits-=8;take((acc>>bits)&255);acc&=(1<<bits)-1;}
 }
 if(place!==1||partial!==0||acc!==0)throw Error("incomplete key stream");
}
export function combineEncodedShards(parts){
 const shards=[...parts].sort((a,b)=>a.index-b.index),{n,M}=shards[0],g=projectiveRows(n);
 const K=shards.length,expected=Array.from({length:K},()=>[]),seen=new Set,allowed=Array.from({length:K},()=>new Set);
 let orbits=0;
 for(const [a,b,c,d] of finiteDirections(g)){const id=g.index[a*n+c],mirror=g.index[a*n+(n-c)%n];
  if(seen.has(id))continue;assert(!seen.has(mirror));seen.add(id);seen.add(mirror);
  const index=orbits++%K;expected[index].push([a,c,id===mirror?1:2]);allowed[index].add(id);allowed[index].add(mirror);
 }
 const count=shards.reduce((a,s)=>a+s.missing,0),keys=new Float64Array(count),hist=Array(M+1).fill(0),pure=Array(n).fill(-1),rotated=Array(n).fill(-1);
 let used=0,pairs=0,total=0;
 for(let i=0;i<K;i++){const r=shards[i];assert.deepEqual([r.n,r.M,r.index,r.shards,r.allDirections,r.allOrbits,r.charts],[n,M,i,K,g.repr.length,orbits,expected[i].length]);
  assert.deepEqual(r.orbits.map(row=>row.slice(0,3)),expected[i]);assert.equal(r.coveredDirections,allowed[i].size);
  assert.equal(r.missing,r.orbits.reduce((a,v)=>a+v[2]*v[4],0));assert.equal(r.pairs,r.orbits.reduce((a,v)=>a+v[3],0));
  assert.equal(r.total,allowed[i].size*g.canonical.length*n);assert.equal(r.missing+r.hist.reduce((a,b)=>a+b,0),r.total);
  for(let j=0;j<=M;j++)hist[j]+=r.hist[j];for(let j=0;j<n;j++){if(r.pure[j]>=0){assert(pure[j]<0);pure[j]=r.pure[j];}if(r.rotated[j]>=0){assert(rotated[j]<0);rotated[j]=r.rotated[j];}}
  const start=used;
  decodeKeys(r.tail,key=>{let v=key;const d=v%n;v=(v-d)/n;const c=v%n;v=(v-c)/n;const b=v%n,a=(v-b)/n;
   assert(a<n&&((a*d-b*c-1)%n+n)%n===0);assert(allowed[i].has(g.index[a*n+c]));
   const neg=((((n-a)%n*n+(n-b)%n)*n+(n-c)%n)*n+(n-d)%n);assert(key<=neg);keys[used++]=key;
  });assert.equal(used-start,r.missing);pairs+=r.pairs;total+=r.total;
 }
 assert.equal(total,g.repr.length*g.canonical.length*n);assert.equal(used,count);
 return finishTail(n,M,keys,hist,pure,rotated,total,orbits,pairs);
}
if(process.argv[1]?.endsWith("merge-compact-borel-shards.mjs")){
 const files=fs.readdirSync(process.argv[2]).filter(s=>/^shard-\d+\.json$/.test(s)),r=combineEncodedShards(files.map(s=>JSON.parse(fs.readFileSync(path.join(process.argv[2],s),"utf8"))));
 fs.writeFileSync(process.argv[3],JSON.stringify(r)+"\n");console.log(JSON.stringify({n:r.n,group:r.group,tail:r.tail,charts:r.charts,diameter:r.signed.length-1}));
}
