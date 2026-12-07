import fs from "node:fs";
import path from "node:path";
import assert from "node:assert/strict";
export function combine(directory,manifestFiles){
 const shards=manifestFiles.map(file=>({file,r:JSON.parse(fs.readFileSync(file,"utf8"))})).sort((a,b)=>a.r.index-b.r.index),{n,M}=shards[0].r;
 const profile=Array(M+1).fill(0),pure=Array(n).fill(-1),rotated=Array(n).fill(-1);
 let count=0,pairs=0,charts=0,total=0,covered=0;
 for(let i=0;i<shards.length;i++){
  const {r}=shards[i];assert.deepEqual([r.n,r.M,r.shards,r.index,r.allDirections,r.allOrbits],[n,M,shards.length,i,shards[0].r.allDirections,shards[0].r.allOrbits]);
  for(let j=0;j<=M;j++)profile[j]+=r.hist[j];
  for(let k=0;k<n;k++){if(r.pure[k]>=0){assert(pure[k]<0);pure[k]=r.pure[k];}if(r.rotated[k]>=0){assert(rotated[k]<0);rotated[k]=r.rotated[k];}}
  count+=r.missing;total+=r.total;charts+=r.charts;covered+=r.coveredDirections;pairs+=r.pairs;
 }
 assert.equal(charts,shards[0].r.allOrbits);assert.equal(covered,shards[0].r.allDirections);
 const gcd=(a,b)=>b?gcd(b,a%b):a,phi=Array.from({length:n},(_,i)=>gcd(n,i)===1).filter(Boolean).length;
 let theoretical=n**3;for(let f=2,p=n;f<=p;f++)if(!(p%f)){while(!(p%f))p/=f;theoretical=theoretical/(f*f)*(f*f-1);}
 assert.equal(theoretical,total*2);assert.equal(total,covered*n*phi/2);assert.equal(profile.reduce((a,b)=>a+b,0)+count,total);
 // Sixteen bytes per missing matrix, plus the binary I/O buffer. A high-part
 // subtable narrows searches to a small tail segment and costs about n² words.
 const keys=new Float64Array(count);
 if(count>0xffffffff)throw Error("tail exceeds the supported index range");
 const buf=Buffer.alloc(1<<20);let used=0;
 for(const {file,r}of shards){const f=file.replace(/\.json$/,".bin");assert.equal(fs.statSync(f).size,r.missing*8);const fd=fs.openSync(f,"r");
  for(let at=0;at<r.missing*8;){const wanted=Math.min(buf.length,r.missing*8-at);let read=0;
   while(read<wanted){const got=fs.readSync(fd,buf,read,wanted-read,at+read);if(!got)throw Error("short tail record");read+=got;}
   for(let i=0;i<read;i+=8)keys[used++]=buf.readUInt32LE(i)+4294967296*buf.readUInt32LE(i+4);at+=read;
  }fs.closeSync(fd);
 }
 assert.equal(used,count);return finishTail(n,M,keys,profile,pure,rotated,total,charts,pairs);
}
export function finishTail(n,M,keys,profile,pure,rotated,total,charts,pairs){
 const count=keys.length,depth=new Uint32Array(count),queue=new Uint32Array(count);
 keys.sort();const block=n*n,offset=new Uint32Array(block+1);let s=0;
 for(let i=0;i<count;i++){if(i&&keys[i]===keys[i-1])throw Error("duplicate tail member");const k=Math.floor(keys[i]/block);while(s<=k)offset[s++]=i;}
 while(s<offset.length)offset[s++]=count;
 function locate(v){const k=Math.floor(v/block);let lo=offset[k],hi=offset[k+1];while(lo<hi){const mid=lo+Math.floor((hi-lo)/2);if(keys[mid]<v)lo=mid+1;else hi=mid;}return lo<count&&keys[lo]===v?lo:-1;}
 const mod=x=>(x%n+n)%n,enc=(a,b,c,d)=>((a*n+b)*n+c)*n+d,canon=(a,b,c,d)=>Math.min(enc(a,b,c,d),enc(mod(-a),mod(-b),mod(-c),mod(-d)));
 function neighbors(z){const d=z%n;z=(z-d)/n;const c=z%n;z=(z-c)/n;const b=z%n,a=(z-b)/n;return [canon(a,mod(a+b),c,mod(c+d)),canon(a,mod(b-a),c,mod(d-c)),canon(b,mod(-a),d,mod(-c))];}
 let end=0;for(let i=0;i<count;i++)if(neighbors(keys[i]).some(z=>locate(z)<0)){depth[i]=M+1;queue[end++]=i;}
 const firstTail=end;for(let at=0;at<end;at++){const i=queue[at],h=depth[i];profile[h]=(profile[h]??0)+1;
  for(const z of neighbors(keys[i])){const k=locate(z);if(k>=0&&!depth[k]){depth[k]=h+1;queue[end++]=k;}}
 }
 assert.equal(end,count);const signed=profile.map(v=>2*v);
 for(let k=0;k<n;k++){if(pure[k]<0){const i=locate(canon(1,k,0,1));assert(i>=0);pure[k]=depth[i];}
  if(rotated[k]<0){const i=locate(canon(0,n-1,1,k));assert(i>=0);rotated[k]=depth[i];}
  signed[pure[k]]--;const h=rotated[k]+1;signed[h]=(signed[h]??0)+1;
 }while(signed.at(-1)===0)signed.pop();assert.equal(signed.reduce((a,b)=>a+b,0),2*total);assert.equal(signed[0],1);
 return {n,M,charts,enumeratedHalfwordPairs:pairs,group:total*2,tail:count,firstTail,projective:profile,signed,translation:pure,rotated};
}
if(process.argv[1]&&process.argv[1].endsWith("merge-borel-tail-shards.mjs")){
 const base=process.argv[2],output=process.argv[3],files=fs.readdirSync(base).filter(s=>/^shard-\d+\.json$/.test(s)).map(x=>path.join(base,x));
 const r=combine(base,files);fs.writeFileSync(output,JSON.stringify(r)+"\n");const peak=r.signed.indexOf(Math.max(...r.signed));
 const bad=[];for(let i=1;i<r.signed.length;i++)if(i<=peak?r.signed[i]<r.signed[i-1]:r.signed[i]>r.signed[i-1])bad.push(i);
 console.log(JSON.stringify({n:r.n,order:r.group,tail:r.tail,charts:r.charts,diameter:r.signed.length-1,peak,violations:bad}));
}
