"use strict";
const T=10080,p=new Uint8Array(2*T);p[0]=1;for(let w=1;w<=9;w++)for(let i=w;i<p.length;i++)p[i]^=p[i-w];
if(p.slice(T).some((v,i)=>v!==p[i]))throw Error("two-period recurrence");
const exceptions=[];for(let b=1;b<T;b++){let r=0;while(r<b&&(!p[r]||p[r+b]))r++;if(r===b)exceptions.push(b);}
function D(k,b){let s=1n;for(let w=1;w<=k;w++)s^=s<<BigInt(w*b);return s;}
function rem(s,d){let n=d.toString(2).length;while(s&&s.toString(2).length>=n)s^=d<<BigInt(s.toString(2).length-n);return s;}
const d=D(9,1),periodRemainder=rem(1n^(1n<<BigInt(T)),d);if(periodRemainder)throw Error("wrong parity period");
const primeWitness=[2,3,5,7].map(q=>{let i=0;while(i<T&&p[i]===p[(i+T/q)%T])i++;if(i===T)throw Error("nonminimal period");return[q,i];});
if(exceptions.join(",")!=="1,3,4")throw Error("exceptions");
const remainder=exceptions.map(b=>rem(D(8,b),d).toString(16));if(remainder.includes("0"))throw Error("polynomial transfer remains");
console.log(JSON.stringify({period:T,primeWitness,exceptional_small_scales:exceptions,exceptional_remainders_hex:remainder}));