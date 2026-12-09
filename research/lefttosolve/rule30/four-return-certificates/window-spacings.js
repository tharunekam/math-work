'use strict';
const {envelope}=require('./window-envelope.js');
const fs=require('node:fs');
const data=JSON.parse(fs.readFileSync(process.argv[2]||'geometry-r37.json','utf8'));
const r=data.rank,R=data.geometry.phases,records=[39,40,42,46,49,53,55,56,57];
function diameter(k) {
  let lo=0n,hi=1n;
  while(envelope(hi,r,R,records)<k)hi*=2n;
  while(hi-lo>1n) {
    const mid=(lo+hi)/2n;
    if(envelope(mid,r,R,records)>=k)hi=mid;else lo=mid;
  }
  return 2n*(hi-1n);
}
const windows=[10n**12n,2n**45n,2n**58n,2n**63n,10n**21n];
const counts=[3n,4n,5n,10n,100n,1000n,1000000n];
for(const H of windows)console.log('window',String(H),'upper',String(envelope((H+1n)/2n,r,R,records)));
for(const k of counts)console.log('count',String(k),'diameter',String(diameter(k)));
