import {maximalConductors} from '../make-weight11-period-quotas.mjs';
const D=1n<<32n;
function cube(x){let a=0n,b=1n;while(b**3n<=x)b*=2n;while(a+1n<b){const c=(a+b)/2n;if(c**3n<=x)a=c;else b=c;}return a;}
const rows=maximalConductors(11).map(B=>{const ds=[];for(let i=1;i*i<=B;i++)if(B%i===0){ds.push(i);if(i*i!==B)ds.push(B/i);}
 const u=ds.reduce((s,b)=>s+cube(D**3n/BigInt(b))+1n,0n);const t=1n+(33n*BigInt(B)**2n*u+D-1n)/D;
 return{B,divisors:ds.length,upper_divisor_sum:String(u),rootThreshold:String(t),cubeThreshold:String(t**3n)};}).sort((a,b)=>BigInt(a.cubeThreshold)<BigInt(b.cubeThreshold)?1:-1);
console.log(JSON.stringify({scale:String(D),rows},null,2));
