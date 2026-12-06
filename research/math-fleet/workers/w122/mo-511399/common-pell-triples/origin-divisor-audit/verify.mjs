import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
function divisorOriginCheck(eligible){
 function factor(n,primes){for(let p=2n;p*p<=n;p=p===2n?3n:p+2n){while(n%p===0n){primes.set(p,(primes.get(p)||0)+1);n/=p;}}if(n>1n)primes.set(n,(primes.get(n)||0)+1);}
 function divisors(primes){let d=[1n];for(const [p,e] of primes){const previous=d.slice();let v=1n;for(let j=1;j<=e;j++){v*=p;for(const x of previous)d.push(x*v);}}return d;}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 function sqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
 let totalDiv=0,candidates=0;const triples=[];
 for(const row of eligible){
   const n=BigInt(row[3]),d=BigInt(row[4]),p=104n,q=125n,primes=new Map();
   factor(n,primes);factor(n-p*d,primes);
   for(const e of divisors(primes)){totalDiv++;if(e>=n||(n-e)%(p*d))continue;
     const k=(n-e)/(p*d);if(k<2n||q*d*k>=n)continue;candidates++;
     const a=k*(n-p*d),b=k*(n-q*d),f=n-q*d*k;
     if(a%e||b%f)continue;
     const j=a/e,l=b/f,y=sqrt(k*j*l),input=gcd(k-1n,gcd(j-1n,l-1n));
     triples.push({coordinate:[n,d].map(String),k:String(k),x:String(input),coefficients:[k-1n,j-1n,l-1n].map(z=>String(z/input)),root:y*y===k*j*l?String(y):null});
   }
 }
 triples.sort((a,b)=>BigInt(a.coordinate[0])*BigInt(b.coordinate[1])<BigInt(b.coordinate[0])*BigInt(a.coordinate[1])?-1:1);
 return {totalDiv,candidates,triples};
}
const receipt = JSON.parse(readFileSync(new URL('../all-origins-21840f.json', import.meta.url)));
const expected = JSON.parse(readFileSync(new URL('./result.json', import.meta.url)));
const result = divisorOriginCheck(receipt.group.eligible);
assert.deepEqual(result, expected);
assert.equal(result.triples.filter(row => row.root !== null).length, 6);
console.log('Checked', result.totalDiv, 'divisors and', result.candidates, 'possible quotients.');
