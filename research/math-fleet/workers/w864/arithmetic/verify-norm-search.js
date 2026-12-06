"use strict";
// Independent receipt replay: factors supplied as witnesses, no factoring or probable-prime algorithms.
function check(packet, additionalPrime = () => false) {
 const need=(yes,reason)=>{if(!yes)throw Error(reason);};
 const modpow=(b,e,n)=>{let v=1n;for(const bit of e.toString(2)){v=v*v%n;if(bit==="1")v=v*b%n;}return v;};
 function gcd(a,b){a=a<0n?-a:a;while(b){const r=a%b;a=b;b=r;}return a;}
 function primeSmall(p){if(p<2n)return false;for(let f=2n;f*f<=p;f++)if(p%f===0n)return false;return true;}
 const checked=new Set();
 function prime(p){
   if(checked.has(p))return true;
   const c=packet.certificates[String(p)];
   if(!c){
     if(!additionalPrime(p))return false;
     checked.add(p);return true;
   }
   if(c.trial)need(p<=1000000n&&primeSmall(p),"trial primality");
   else if(c.normOne){
     const {D:raw,witnesses}=c.normOne,D=BigInt(raw);
     need(p>2n&&p%2n===1n&&gcd(D,p)===1n,"quadratic algebra");
     let F=1n;const seen=new Set();
     function tracePower(a,b,e){
       let r=1n,s=0n;
       for(const bit of e.toString(2)){
         [r,s]=[(r*r+D*s*s)%p,2n*r*s%p];
         if(bit==="1")[r,s]=[(a*r+D*b*s)%p,(a*s+b*r)%p];
       }
       return [r,s];
     }
     for(const [rawQ,e,rawA,rawB]of witnesses){
       const q=BigInt(rawQ),a=BigInt(rawA),b=BigInt(rawB);
       need(q>=2n&&q<p&&!seen.has(q)&&Number.isSafeInteger(e)&&e>0,"q in norm-one certificate");
       seen.add(q);need(prime(q)&&(p+1n)%q**BigInt(e)===0n,"factored part of p+1");
       need((a*a-D*b*b-1n)%p===0n,"norm must be one");
       const [u,v]=tracePower(a,b,p+1n),[x,y]=tracePower(a,b,(p+1n)/q);
       need(u===1n&&v===0n&&gcd(gcd(x-1n,y),p)===1n,"quadratic power order");
       F*=q**BigInt(e);
     }
     need((p+1n)%F===0n&&(F-1n)**2n>p,"norm-one order threshold");
   }
   else {
     let F=1n;const seen=new Set();
     for(const [str,e,w]of c.pocklington){const q=BigInt(str),a=BigInt(w);
       need(q>=2n&&q<p&&!seen.has(q)&&Number.isSafeInteger(e)&&e>0,"Pocklington factors");seen.add(q);
       need(prime(q)&&(p-1n)%(q**BigInt(e))===0n&&modpow(a,p-1n,p)===1n&&gcd(modpow(a,(p-1n)/q,p)-1n,p)===1n,"Pocklington witness");
       F*=q**BigInt(e);
     }
     need((p-1n)%F===0n&&F*F>p,"known factor must exceed square root");
   }
   checked.add(p);return true;
 }
 for(const p of Object.keys(packet.certificates))prime(BigInt(p));
 const divisors=n=>{let d=[];for(let i=1;i<=n;i++)if(n%i===0)d.push(i);return d;};
 function group(d){const fs=[];for(const e of divisors(d)){need(Array.isArray(packet.cyclotomicFactors[e]),"missing component "+e);fs.push(...packet.cyclotomicFactors[e].map(BigInt));}
   need(fs.every(p=>p>1n)&&fs.reduce((x,y)=>x*y,1n)===3n**BigInt(d)-1n,"product at "+d);return fs;}
 function fourth(v){let l=0n,h=1n;while(h**4n<=v)h*=2n;while(h-l>1n){const u=(h+l)/2n;if(u**4n<=v)l=u;else h=u;}return l;}
 const actualHit=(N,k)=>({k:String(k),N:String(N),isPrime:prime(N),fermat:modpow(3n,k**4n,N)===1n});
 function sameHits(a,b){return JSON.stringify(a.sort((x,y)=>Number(BigInt(x.k)-BigInt(y.k))))===JSON.stringify(b.slice().sort((x,y)=>Number(BigInt(x.k)-BigInt(y.k))));}
 let excludedCofactors=0,arithmeticObstructions=0,completeOrders=0,witnesses=[];
 need(packet.orders.length===packet.limitOrder&&packet.cofactors.length===packet.limitCofactor-1,"coverage list lengths");
 for(let d=1;d<=packet.limitOrder;d++){
   const r=packet.orders[d-1];need(r.d===d,"order index");const fs=group(d);
   const isComplete=fs.every(prime);need(isComplete===r.complete,"order completeness flag");
   if(!isComplete)continue;
   const all=new Set([1n]);
   let usedTwo=false;
   for(const p of fs){if(p===2n){if(usedTwo)continue;usedTwo=true;}else if(p%8n!==1n)continue;
     for(const v of [...all])all.add(v*p);}
   need(all.size===r.eligibleDivisors,"divisor count");const hits=[];
   for(const v of all){const k=fourth(v-1n);if(k>0n&&k**4n===v-1n&&k**4n%BigInt(d)===0n){
       const h=actualHit(v,k);hits.push(h);if(!h.isPrime&&h.fermat)witnesses.push(h);}}
   need(sameHits(hits,r.hits),"order hits "+d);completeOrders++;
 }
 for(let t=2;t<=packet.limitCofactor;t++){
   const r=packet.cofactors[t-2];need(r.t===t,"cofactor index");
   if(r.obstruction){let blocks=t%4===0;for(let p=3;p<=t;p+=2)if(t%p===0&&primeSmall(BigInt(p))&&p%8!==1)blocks=true;need(blocks,"root-of-minus-one obstruction");arithmeticObstructions++;continue;}
   const fs=group(t-1),complete=fs.every(prime);need(complete===r.complete,"cofactor completeness");
   const announced=r.factors.flatMap(([p,e])=>Array(e).fill(p)).sort();need(JSON.stringify(fs.map(String).sort())===JSON.stringify(announced),"cofactor factors");
   if(!complete)continue;const hits=[];
   for(const q of new Set(fs)){const N=BigInt(t)*q,k=fourth(N-1n);if(k>0n&&k**4n===N-1n){const h=actualHit(N,k);hits.push(h);if(h.fermat)witnesses.push(h);}}
   need(sameHits(hits,r.hits),"cofactor hits "+t);excludedCofactors++;
 }
 return {completeOrders,totalOrders:packet.limitOrder,arithmeticObstructions,fullyFactoredCofactors:excludedCofactors,totalCofactors:packet.limitCofactor-1,certifiedPrimes:checked.size,witnesses};
}
module.exports={check};
if(require.main===module)console.log(JSON.stringify(check(JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8"))),null,2));
