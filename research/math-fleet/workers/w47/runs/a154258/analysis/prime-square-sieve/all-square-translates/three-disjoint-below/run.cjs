'use strict';
const fs=require('node:fs');
const path=require('node:path');
const os=require('node:os');
const crypto=require('node:crypto');
const zlib=require('node:zlib');
const {findRows}=require('./find-rows.cjs');
const {verifyAll}=require('./replay.cjs');
const [start,stop,directory]=process.argv.slice(2);
const lo=Number(start),hi=Number(stop);
if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo>hi||lo<3200001||hi>3300000)throw Error('invalid range');
fs.mkdirSync(directory,{recursive:true});
const records=[];
for(let a=lo;a<=hi;a+=100){
  const b=Math.min(a+99,hi),rows=findRows(a,b),replay=verifyAll(rows);
  const bytes=Buffer.from(JSON.stringify(rows)+'\n');
  const archive='rows-'+a+'-'+b+'.json.gz';
  const zipped=zlib.gzipSync(bytes,{level:6});
  fs.writeFileSync(path.join(directory,archive),zipped);
  const hash=input=>crypto.createHash('sha256').update(input).digest('hex');
  const receipt={...replay,archive,sha256:hash(bytes),compressed_sha256:hash(zipped)};
  fs.writeFileSync(path.join(directory,'receipt-'+a+'-'+b+'.json'),JSON.stringify(receipt,null,2)+'\n');
  records.push(receipt);
  console.log(JSON.stringify(receipt));
}
fs.writeFileSync(path.join(directory,'shard-'+lo+'-'+hi+'.json'),JSON.stringify({lo,hi,source:process.env.SOURCE_PIN,command:process.argv.slice(1),node:process.version,platform:os.platform(),records},null,2)+'\n');
