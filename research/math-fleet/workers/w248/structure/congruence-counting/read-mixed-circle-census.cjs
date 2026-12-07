'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),crypto=require('node:crypto');
function readCirclePacket(label,dir=__dirname){
 const read=f=>JSON.parse(fs.readFileSync(path.join(dir,f),'utf8')),meta=read('bounded-mixed-circle-levels-'+label+'-index.json');
 const levels=new Map();let prev=0;
 for(const name of meta.parts){
  if(!/^bounded-mixed-circle-levels-[a-z0-9-]+\.json$/.test(name))throw Error('invalid circle shard');
  const s=read(name),b=zlib.inflateSync(Buffer.from(s.zlib,'base64'));
  if(b.length!==s.bytes||crypto.createHash('sha256').update(b).digest('hex')!==s.sha256)throw Error('circle checksum '+name);
  let pos=0;
  for(const n of s.levels){
   if(!Number.isSafeInteger(n)||n<=prev||n%2!==1)throw Error('level order');
   const len=1+Math.floor(n/2);const v=Int8Array.from(b.subarray(pos,pos+len),h=>h-1);
   if(v.length!==len||v.some(h=>h>2*meta.K||h< -1))throw Error('circle size or height '+n);
   levels.set(n,v);prev=n;pos+=len;
  }
  if(pos!==b.length)throw Error('extra circle bytes');
 }
 return {meta,levels};
}
module.exports={readCirclePacket};
