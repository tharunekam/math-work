import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const config=JSON.parse(readFileSync(new URL("rectangle-order-cutoff-61.json",import.meta.url),"utf8"));
const S=1n<<64n;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function reduced(n,d){const g=gcd(n,d);return [String(n/g),String(d/g)];}

function smallPrimes(X,S,smallLimit,hash) {
  const smallest=new Uint32Array(X+1);
  for(let i=2;i<=X;i++)if(!smallest[i]){
    smallest[i]=i;
    if(i*i<=X)for(let j=i*i;j<=X;j+=i)if(!smallest[j])smallest[j]=i;
  }
  function pow(a,e,p){let z=1;for(;e;e=Math.floor(e/2)){
    if(e%2)z=z*a%p;a=a*a%p;
  }return z;}
  const credit=[new Float64Array(smallLimit),new Float64Array(smallLimit)];
  let rectangle=0n,count=0;
  for(let p=5;p<=X;p+=2)if(smallest[p]===p){
    const o=[p-1,p-1];
    for(let t=p-1;t>1;){
      const q=smallest[t];while(t%q===0)t/=q;
      for(let i=0;i<2;i++)while(o[i]%q===0 && pow(i+2,o[i]/q,p)===1)o[i]/=q;
    }
    for(let i=0;i<2;i++)if(o[i]<smallLimit)credit[i][o[i]]+=31-Math.clz32(p);
    const d=BigInt(o[0])*BigInt(o[1]);
    rectangle+=(S+d-1n)/d;count++;
    hash.update([p,...o].join(" ")+"\n");
  }
  return {credit,rectangle,count};
}

function dyadicBands(config,credit) {
  const S=1n<<64n,X=BigInt(config.X),small=2**config.small_exponent;
  const phi=Uint32Array.from({length:small},(_,i)=>i);
  for(let p=2;p<small;p++)if(phi[p]===p)for(let n=p;n<small;n+=p)phi[n]-=phi[n]/p;
  const ceil=(a,b)=>(a+b-1n)/b;
  const plus=([a,b],[c,d])=>[a*d+b*c,b*d];
  const times=([a,b],[c,d])=>[a*c,b*d];
  const less=([a,b],[c,d])=>a*d<c*b;
  const sums=[];
  for(let index=0;index<2;index++){
    const gn=index?65n:1n,gd=index?41n:1n;
    const first=index?15:23;
    const rows=[];
    for(let j=0;j<config.K;j++){
      const L=1n<<BigInt(j),H=2n*L;
      const e=config.thresholds[index][j],isSmall=e===22;
      const bn=isSmall?89n:BigInt(e),bd=isSmall?4n:1n,B=1n<<BigInt(e);
      let v=0n;
      if(H<=BigInt(small)){
        for(let n=Math.max(first,Number(L));n<Number(H);n++){
          const N=BigInt(n),known=BigInt(credit[index][n]);
          const available=gn*BigInt(phi[n])+(2n-known)*gd;
          if(available<0n)throw Error("incorrect divisor credit");
          const high=available*bd/(gd*bn);
          const middle=isSmall?0n:(B-1n)/N-(X-1n)/N;
          v+=ceil(S*(high+middle),N*N);
        }
      }else{
        const rho=[(4n-1n)*(9n-1n)*(25n-1n)*(49n-1n),4n*9n*25n*49n];
        const phiSum=plus(times(rho,plus([347n,500n],[1n,L])),[210n,L]);
        const s2=[L+2n,2n*L**2n],s3=[3n*L+8n,8n*L**3n];
        let bound=times(plus(times([gn,gd],phiSum),times([2n,1n],s2)),[bd,bn]);
        if(!isSmall){
          const all=times([B,1n],s3),middle=plus(times([B-X,1n],s3),s2);
          bound=plus(bound,less(all,middle)?all:middle);
        }
        v=ceil(S*bound[0],bound[1]);
      }
      rows.push(String(v));
    }
    sums.push(rows);
  }
  return sums;
}

assert.equal(config.X,5000000);
assert.equal(config.K,33);
assert.equal(config.small_exponent,17);
assert.equal(config.Y,String(1n<<61n));
assert(config.thresholds.every(row=>row.length===config.K && row.every(v=>Number.isInteger(v)&&v>=22)));
// The two rational logarithmic inequalities are certified by integer exponentiation.
assert(3n**41n < 2n**65n && 2n**89n < BigInt(config.X)**4n);
assert(2n**22n < BigInt(config.X) && 3n**14n < BigInt(config.X));
// exp(347/500) > 2 by its first seven Taylor terms.
let expNum=0n,factor=1n;
for(let k=0;k<=6;k++){
  if(k)factor*=BigInt(k);
  expNum+=347n**BigInt(k)*500n**BigInt(6-k)*(720n/factor);
}
assert(expNum>2n*500n**6n*720n);
const digest=createHash("sha256");
const scan=smallPrimes(config.X,S,2**config.small_exponent,digest);
assert.equal(scan.count,config.direct_prime_count);
assert.equal(digest.digest("hex"),config.direct_order_sha256);
assert.equal(String(scan.rectangle),config.direct_dyadic64);
const bands=dyadicBands(config,scan.credit);
assert.deepEqual(bands,config.bands);
const tail=bands.map(v=>v.reduce((s,x)=>s+BigInt(x),0n));
assert.deepEqual(tail.map(String),config.tail_dyadic64);
const primes=[2n,3n,5n,7n,11n,13n,17n,19n];
const W=primes.reduce((n,p)=>n*p,1n),units=primes.reduce((n,p)=>n*(p-1n),1n);
assert.deepEqual([String(W),String(units)],[config.wheel,config.wheel_phi]);
const Y=BigInt(config.Y),U=1n<<BigInt(config.K),count=(Y/W+1n)*units+BigInt(primes.length);
assert.equal(String(count),config.prime_count_upper);
const n=(40n*scan.rectangle+25n*tail[0]+16n*tail[1])*U**2n+41n*count*S;
const d=40n*S*U**2n;
assert.deepEqual(reduced(n,d),config.rectangle_upper);
const missing=912n*d-1225n*n;assert(missing>0n);
assert.deepEqual(reduced(missing,1225n*d),config.missed_lower);
console.log("Verified exact orders at",scan.count,"primes through",config.X,
  "and an elementary upper bound through",config.Y);
console.log("At least",config.missed_lower.join("/"),
  "of the exponent plane survives every one-rectangle-per-prime choice and the supported algebraic grids.");
