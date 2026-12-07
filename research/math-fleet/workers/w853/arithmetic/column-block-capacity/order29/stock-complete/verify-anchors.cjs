'use strict';
const crypto=require('node:crypto'),inputs=require('./proof/stock-inputs.json'),hashes=require('./proof/digests.json');
for(const [n,oid] of Object.entries(hashes)){const b=Buffer.from(inputs[n]);if(crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==oid)throw Error('stock input '+n);}
const api=require('./proof/loader')(inputs),exact=require('./proof/exact-anchor.cjs').enumerate;
for(const [label,inner] of [['natural',[0]],['swap-1-2',[0,2,1]]]){const got=exact(29,inner,api.get('./sparse-inner-minors').minor),old=require('./inputs/'+label+'.json');
for(const k of ['n','inner','permanent','weights','minorCalls'])if(JSON.stringify(got[k])!==JSON.stringify(old[k]))throw Error('reference '+label+' '+k);
if(label==='natural'){const prod=api.get('./natural-occupancy-21-36.json').find(r=>r.n===29);if(prod.naturalPermanent!==got.permanent||JSON.stringify(prod.occupancyNumerators)!==JSON.stringify(got.weights.slice(1)))throw Error('natural Gibbs plane');}
console.log(JSON.stringify({label,permanent:got.permanent,minorCalls:got.minorCalls}));}
