#!/usr/bin/env node
import fs from "node:fs";
function certifyCandidates(candidates,prior){
 const certs={...prior},factored={},cache=new Map,failed=new Set;
 const P=[];const sieve=new Uint8Array(100001);
 for(let q=2;q<=100000;q++)if(!sieve[q]){P.push(q);if(q*q<=100000)for(let n=q*q;n<=100000;n+=q)sieve[n]=1;}
 function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;}
 function power(a,k,n){let v=1n;for(;k;k/=2n,a=a*a%n)if(k%2n)v=v*a%n;return v;}
 function probable(n){if(n<2n)return false;if(n===2n)return true;if(n%2n===0n)return false;let s=0,d=n-1n;while(d%2n===0n){d/=2n;s++;}for(let a of [2n,3n,5n,7n,11n,13n,17n,19n,23n]){if(a===n)return true;let x=power(a,d,n);if(x===1n||x===n-1n)continue;let b=false;for(let j=1;j<s;j++){x=x*x%n;if(x===n-1n){b=true;break;}}if(!b)return false;}return true;}
 function rho(n){for(let t=1n;t<=6n;t++){let x=0n,y=t+2n,z=0n,r=1,g=1n,iterations=0;const f=v=>(v*v+2n*t+1n)%n;
 while(g===1n&&iterations<900000){x=y;for(let i=0;i<r;i++)y=f(y);iterations+=r;
 for(let j=0;j<r&&g===1n;j+=64){z=y;let w=1n,l=Math.min(64,r-j);for(let i=0;i<l;i++){y=f(y);w=w*(x-y)%n;}g=gcd(w,n);iterations+=l;}r*=2;}
 if(g===n){do{z=f(z);g=gcd(x-z,n);}while(g===1n);}if(g>1n&&g<n)return g;}return 0n;}
 function factors(n){if(n<=1n)return[];let key=String(n);if(cache.has(key))return cache.get(key);let r=n,a=[];for(let q of P){const p=BigInt(q);if(p*p>r)break;while(r%p===0n){a.push(p);r/=p;}}if(r>1n){if(probable(r))a.push(r);else{let g=rho(r);if(g)a.push(...factors(g),...factors(r/g));else a.push(r);}}cache.set(key,a);return a;}
 function prime(n){const key=String(n);if(certs[key])return true;if(failed.has(key)||!probable(n))return false;
 if(n<=100000000n){for(let p=2n;p*p<=n;p++)if(n%p===0n)return false;certs[key]={small:true};return true;}
 let mult=new Map;for(let q of factors(n-1n))mult.set(q,(mult.get(q)??0)+1);
 let usable=1n,w=[];for(let [q,k]of[...mult].sort((a,b)=>a[0]>b[0]?-1:1)){if(!prime(q))continue;let witness=0n;for(let a=2n;a<=90n;a++)if(power(a,n-1n,n)===1n&&gcd(power(a,(n-1n)/q,n)-1n,n)===1n){witness=a;break;}if(!witness)continue;w.push([String(q),k,String(witness)]);usable*=q**BigInt(k);if(usable*usable>n)break;}
 if(usable*usable>n){certs[key]={factors:w};return true;}failed.add(key);return false;}
 for(let [D,i]of candidates){const n=BigInt(D),ps=[...new Set(factors(n).filter(q=>prime(q)).map(String))];if(ps.length){let qs=factored[i]??=[];for(let q of ps)if(!qs.includes(q))qs.push(q);}}
 const added={};for(let [n,c]of Object.entries(certs))if(!prior[n])added[n]=c;return {group_factors:factored,certificates:added};
}
const [candidateFile,baselineProofs]=process.argv.slice(2);
if(!candidateFile||!baselineProofs)throw Error("expected candidates and prior partition certificate filenames");
const candidates=JSON.parse(fs.readFileSync(candidateFile,"utf8"));
const baseline=JSON.parse(fs.readFileSync(baselineProofs,"utf8")).prime_certificates;
process.stdout.write(JSON.stringify(certifyCandidates(candidates,baseline))+"\n");
