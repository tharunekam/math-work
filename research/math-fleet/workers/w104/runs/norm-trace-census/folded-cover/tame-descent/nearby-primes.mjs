function nearbySeeds(limit,slack){const sieve=new Uint8Array(2*limit+100),primes=[];
 for(let p=2;p<sieve.length;p++)if(!sieve[p]){for(let t=p*p;t<sieve.length;t+=p)sieve[t]=1;if(p<7)continue;let ord=1,v=2%p;while(v!==1){v=2*v%p;ord++}const first=slack===3?16:32;if((ord&(ord-1))!==0||ord<first)primes.push(p)}
 let missed=[],anchors=[];for(let l=3;l<limit;l+=3){let found=false;
 for(const q of primes){if(q>2*l)break;let r=Math.min(l%q,q-l%q);if(r%3===0||q<12*r+slack)continue;anchors.push([l,q,r]);found=true;break}
 if(!found)missed.push(l)}return {missed,anchors}}
import assert from 'node:assert/strict';
for(const [slack,expected] of [[3,[3,6,9,12,15,21]],[1,[3,6,9,15,21]]]){const r=nearbySeeds(20000,slack);assert.deepEqual(r.missed,expected);console.log(slack,r.anchors.length,r.missed);}
