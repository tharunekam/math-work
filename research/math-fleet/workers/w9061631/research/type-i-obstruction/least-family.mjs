import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
if(process.argv.length!==4)throw Error('Usage: node least-family.mjs first-bank-counterexample.json finite-1e18-families.json');
const cert=JSON.parse(readFileSync(process.argv[2],'utf8')), raw=readFileSync(process.argv[3]);
const sha=createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex');
if(sha!=='46a10a401a13af3274914d9b5f97007821f98d05')throw Error('Wrong 10^18 bank snapshot');
const bank=JSON.parse(raw),p=BigInt(cert.p);
if(bank.length!==1684)throw Error('family count');
for(const [a,d,f] of bank){
  const A=BigInt(a),D=BigInt(d),F=BigInt(f);
  if(F<=0n||A<=0n||D<=0n||(5n*A*A*D+1n)%F!==0n||(p+F)%(5n*A*D)===0n)throw Error('10^18 family mismatch');
}
let oneResiduePruned=0,divisorTests=0,found=[];
for(let t=1;t<=3371;t++){
  const M=5*t,r=Number(p%BigInt(M));
  if(r===1){oneResiduePruned++;continue}
  for(let a=1;a<=t;a++)if(t%a===0){
    const N=5*a*t+1,d=t/a;
    // Any f dividing N is in [1,N]. The congruence M|(p+f) fixes f mod M.
    for(let f=((M-r)%M)||M;f<=N;f+=M){divisorTests++;if(N%f===0)found.push({ad:t,a,d,f,e:N/f})}
  }
  if(found.length)break;
}
const want=[{ad:3371,a:3371,d:1,f:103494,e:549}];if(JSON.stringify(found)!==JSON.stringify(want))throw Error('Unexpected first witness');
const t=(p-14491n)/16855n,u=t+7n,h=549n*t+472n,X=3371n*u,Y=h*u,Z=3371n*h*p;
if(!(p===16855n*t+14491n && 0n<X&&X<Y&&Y<Z&&5n*X*Y*Z===p*(X*Y+X*Z+Y*Z)&&5n*X-p===103494n&&X%u===0n&&X%3371n===0n&&(u+p*3371n)%103494n===0n)) throw Error('ordered-decomposition failure');
console.log(JSON.stringify({candidate:p.toString(),checkedThroughProduct:3371,oneResiduePruned,explicitDivisorTests:divisorTests,missedOriginal1e18Families:bank.length,allAtFirstProduct:found,denominators:[X,Y,Z].map(String)},null,2));