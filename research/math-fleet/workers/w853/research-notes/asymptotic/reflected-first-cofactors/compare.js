'use strict';
const fs=require('node:fs');
const path=require('node:path');
const crypto=require('node:crypto');
const {spawnSync}=require('node:child_process');
const arithmetic=path.resolve(process.argv[2]);
const lo=+process.argv[3],hi=+(process.argv[4]||lo);
const {verify}=require(path.join(arithmetic,'exact-cofactor-lags'));
for(let n=lo;n<=hi;n++){
  const cp=spawnSync(path.join(__dirname,'reflected'),[String(n)],{encoding:'utf8',maxBuffer:40<<20});
  if(cp.error||cp.status!==0)throw Error('native recurrence '+n+': '+(cp.error||cp.stderr));
  const lines=cp.stdout.trim().split('\n');
  const P=BigInt(lines.shift()),C=lines.map(line=>line.split(' ').map(BigInt));
  if(C.length!==n||C.some(row=>row.length!==n))throw Error('matrix size');
  const report=verify(n,()=>({P,C}));
  const ref=fs.readFileSync(path.join(arithmetic,`dense-lag-order-${n}.json`));
  if(JSON.stringify(report)!==JSON.stringify(JSON.parse(ref)))throw Error('cofactor lag report '+n);
  const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
  console.log(JSON.stringify({n,minorCount:n*n,cofactorSHA256:sha(cp.stdout),archivedLagSHA256:sha(ref),minimumLagSum:report.minimumLagSum}));
}
