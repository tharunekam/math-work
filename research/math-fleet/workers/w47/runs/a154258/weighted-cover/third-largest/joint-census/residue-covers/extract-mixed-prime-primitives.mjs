import {readFileSync} from 'node:fs';
import {fibonacciOrderGCD,smallPrimes,trial,gcd} from './make-weight11-period-quotas.mjs';
function groupExtract(q,recognized,lib){
 const primes=lib.smallPrimes(1000000),out=[];
 for(const exponent of [2,3])for(const mul of [2,4,6,12]){
 const T=mul*(q**exponent);let C=lib.fibonacciOrderGCD(T);
 for(let r=1;r<T;r++)if(T%r===0){const Y=lib.fibonacciOrderGCD(r);for(let g=lib.gcd(C,Y);g>1n;g=lib.gcd(C,Y))C/=g;}
 const primitive=String(C),known=[];
 function strip(k){const p=BigInt(k);if(C%p!==0n)return;known.push(String(k));while(C%p===0n)C/=p;}
 for(const p of primes)strip(p);for(const [key,t] of Object.entries(recognized))if(t===T)strip(key);
 const trial=lib.trial(T,C,primes);for(const p of trial.factors)strip(p);if(trial.remaining_prime)strip(trial.remaining_prime);
 let slots=0;const B=BigInt(trial.cutoff)+1n;for(let a=C;a>=B;a/=B)slots++;
 out.push({T,known:[...new Set(known)],cofactor:String(C),cutoff:trial.cutoff,slots,checked:trial.checked,primitive});}return out;}
const p=JSON.parse(readFileSync(new URL('./weight12-small-windows/recognized-true-periods.json',import.meta.url),'utf8'));
console.log(JSON.stringify(groupExtract(Number(process.argv[2]),p,{fibonacciOrderGCD,smallPrimes,trial,gcd}),null,2));
