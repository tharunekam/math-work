import { readFileSync } from "node:fs";

function verifyCertificate(row) {
  const {width,perSite,start,step} = row.input;
  const x=BigInt(row.first), h=BigInt(row.period), seen=new Set(), counts=new Map();
  if(x<BigInt(start)||h<=0n||(x-BigInt(start))%BigInt(step)!==0n||h%BigInt(step)!==0n)throw Error("bad progression");
  const defs={R1:[740n,2391n,136n,199n],R2:[35730n,83339n,12460n,83338n]};
  const powMod=(base,e,m)=>{let v=1n%m;for(const b of e.toString(2)){v=v*v%m;if(b==="1")v=v*base%m;}return v;};
  function prime(n){if(n<2n)return false;for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;return true;}
  for(const {round,offset,family,prime:p} of row.records){
    if(!Number.isSafeInteger(p)||!Number.isSafeInteger(offset)||!Number.isSafeInteger(round)||offset<0||offset>=width||round<1||round>perSite||seen.has(p))throw Error("invalid prime or offset");
    const [a,d,l,u]=defs[family],pp=BigInt(p);
    if(!prime(pp))throw Error("reported divisor not prime");
    const k=BigInt(offset),n=x+k, modulus=d*pp;
    // Work directly modulo d*p, including the known denominator.
    const e=l+u*n, power=powMod(10n,e,modulus);
    if((a*power+1n)%modulus!==0n||powMod(10n,u*h,modulus)!==1n)throw Error("divisibility failure at "+family+"/"+offset);
    if(l+u*BigInt(start)<BigInt(String(d*pp).length))throw Error("properness not certified");
    const key=family+"/"+offset,mark=key+"/"+round;if(counts.has(mark))throw Error("duplicate slot");
    counts.set(mark,1);seen.add(p);
  }
  if(counts.size!==2*width*perSite)throw Error("missing positions");
  return{family_count:2,width,min_distinct_prime_factors:perSite,distinct_primes:seen.size,
    largest_prime:Math.max(...seen),first_digits:row.first.length,period_digits:row.period.length};
}

console.log(JSON.stringify(verifyCertificate(JSON.parse(readFileSync(process.argv[2], 'utf8'))),null,2));
