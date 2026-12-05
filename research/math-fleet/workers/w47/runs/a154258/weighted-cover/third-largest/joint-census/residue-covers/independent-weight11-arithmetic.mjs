#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const directory=path.dirname(fileURLToPath(import.meta.url));
const read=name=>JSON.parse(fs.readFileSync(path.join(directory,name),"utf8"));
function fibPair(n) {
    if (n === 0) return [0n, 1n];
    const [a,b] = fibPair(Math.floor(n/2));
    const c = a*(2n*b-a);
    const d = a*a+b*b;
    return n%2 ? [d,c+d] : [c,d];
}


function fibonacciOrderGCD(n) {
 if(n%2)return n%3===0?2n:1n;
 const k=n/2,[a,b]=fibPair(k);
 return k%2===0?a:2n*b-a;
}

function fastGCD(a,b){if(a<0n)a=-a;if(b<0n)b=-b;if(a<b)[a,b]=[b,a];let sh=BigInt(Math.max(0,a.toString(2).length-50));while(b){if(!sh){while(b)[a,b]=[b,a%b];return a;}let h=a>>sh;while(h<8589934592n&&sh){sh-=sh>=16n?16n:sh;h=a>>sh;}if(!sh)continue;let x=Number(h),y=Number(b>>sh),A=1,B=0,C=0,D=1,k=0;while(y>=8192){const q=Math.floor(x/y);if(!q||Math.max(Math.abs(A-q*C),Math.abs(B-q*D))>=2097152)break;[x,y]=[y,x-q*y];[A,B,C,D]=[C,D,A-q*C,B-q*D];k++;}if(k<2){[a,b]=[b,a%b];continue;}let u=BigInt(A)*a+BigInt(B)*b,v=BigInt(C)*a+BigInt(D)*b;if(u<0n)u=-u;if(v<0n)v=-v;if(u<v)[u,v]=[v,u];if(u>=a||v>=b)[a,b]=[b,a%b];else[a,b]=[u,v];}return a;}

function checkPrimes(certs) {
 const complete=new Set(),active=new Set();function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
 function pow(a,n,m){let b=1n;while(n){if(n&1n)b=b*a%m;a=a*a%m;n>>=1n;}return b;}
 function test(key){if(complete.has(key))return;if(active.has(key))throw Error("cyclic certificate");active.add(key);const N=BigInt(key),r=certs[key];if(!r||N<2n)throw Error("missing certificate "+key);
 if(r.small){if(N>100000000n)throw Error("trial limit");for(let q=2n;q*q<=N;q++)if(N%q===0n)throw Error("composite");}
 else{let F=1n,seen=new Set;for(const [ps,exp,as]of r.factors){if(seen.has(ps)||exp<1||!Number.isSafeInteger(exp))throw Error("bad multiplicity");seen.add(ps);test(ps);const p=BigInt(ps),a=BigInt(as);if((N-1n)%p||pow(a,N-1n,N)!==1n||gcd(pow(a,(N-1n)/p,N)-1n,N)!==1n)throw Error("invalid Pocklington evidence");F*=p**BigInt(exp);}if((N-1n)%F||F*F<=N)throw Error("insufficient Pocklington product");}
 active.delete(key);complete.add(key);}
 for(let k of Object.keys(certs))test(k);return{prime_certificates:complete.size,max_bits:Math.max(...[...complete].map(p=>BigInt(p).toString(2).length))};
}
const quota=read("weight11-period-quotas.json");
const ds=[...new Set([...quota.groups.map(g=>g.period),...Object.keys(quota.cases).map(m=>6*Number(m))])].sort((a,b)=>a-b);
let sumBits=0;
for(const d of ds){
    const [a,b]=fibPair(d);
    const content=fastGCD(a,b-1n);
    if(content!==fibonacciOrderGCD(d)) throw Error("Fibonacci common content mismatch "+d);
    sumBits+=content.toString(2).length;
}
const certs={...read("weight11-residue-partitions.json").prime_certificates,...read("weight11-extra-prime-factors.json").additional_certificates};
console.log(JSON.stringify({periods:ds.length,largest:ds.at(-1),sum_content_bitlengths:sumBits,all_direct_gcds_match:true,...checkPrimes(certs)}));
