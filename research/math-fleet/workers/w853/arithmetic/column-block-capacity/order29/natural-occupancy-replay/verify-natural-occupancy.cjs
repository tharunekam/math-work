'use strict';
const crypto=require('node:crypto'),inputs=require('./stock-inputs.json'),hashes=require('./digests.json');
for(const [name,oid] of Object.entries(hashes)){const b=Buffer.from(inputs[name],'utf8');if(crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==oid)throw Error('source mismatch '+name);}
const api=require('./loader')(inputs),r=api.get('./natural-occupancy-21-36.json').find(x=>x.n===29);
const ref=require('./exact-anchor.cjs').enumerate(29,[0],api.get('./sparse-inner-minors').minor);
if(ref.permanent!==r.naturalPermanent||JSON.stringify(ref.weights.slice(1))!==JSON.stringify(r.occupancyNumerators))throw Error('natural occupancy mismatch');console.log(JSON.stringify(ref));
