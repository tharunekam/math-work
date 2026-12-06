// Usage: node least-ordinary-44-winning-primes.mjs least-ordinary-44-winning-primes.json
import {readFileSync} from 'node:fs';
function lucasRing(a,e,n){const mod=x=>(x%n+n)%n;function mul(X,Y){const [u,v]=X,[s,t]=Y;return [mod(u*s-v*t),mod(u*t+v*s+a*v*t)]}let r=[1n,0n],b=[0n,1n];for(;e;e/=2n,b=mul(b,b))if(e%2n)r=mul(r,b);return r};function lucasNorm(a,row,n){const x=(row[0]-1n+n)%n,y=row[1];return (x*x+a*x*y+y*y)%n}

function verify(payload){const packet={certificates:payload.certificates};
 const X=1000000,flags=new Uint8Array(X+1),primes=[];for(let p=2;p<=X;p++)if(!flags[p]){primes.push(p);if(p*p<=X)for(let j=p*p;j<=X;j+=p)flags[j]=1}
 const seen=new Set,verified=new Set;function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function pow(a,k,n){let r=1n;while(k){if(k&1n)r=r*a%n;a=a*a%n;k>>=1n}return r}
 function prime(n){const s=String(n);if(verified.has(s))return;
 if(n<2n)throw Error('too small');if(n<=BigInt(X)**2n){for(const p of primes){const q=BigInt(p);if(q*q>n)break;if(n%q===0n)throw Error('factor found')}}
 else {const node=packet.certificates[s],f=node?.factors,side=node?.side;if(!f||![-1,1].includes(side))throw Error('missing selected prime certificate');
 const m=n+BigInt(side),used=new Set;let F=1n,A=null;
 for(const [ss,e,aa] of f){const q=BigInt(ss),a=BigInt(aa);if(q>=n||q<2n||used.has(ss)||e<1||!Number.isSafeInteger(e))throw Error('invalid certificate node');used.add(ss);prime(q);F*=q**BigInt(e);if(m%F!==0n)throw Error('bad known factor');
 if(side===-1){if(pow(a,m,n)!==1n||gcd(pow(a,m/q,n)+n-1n,n)!==1n)throw Error('invalid Pocklington certificate')}
 else {if(A===null){A=a;if(gcd(a*a-4n,n)!==1n)throw Error('bad quadratic discriminant');const [x,y]=lucasRing(a,m,n);if(x!==1n||y!==0n)throw Error('bad quadratic exponent')}if(a!==A||gcd(lucasNorm(a,lucasRing(a,m/q,n),n),n)!==1n)throw Error('bad quadratic order factor')}
 }if((side===-1?F*F:(F-1n)**2n)<=n)throw Error('insufficient known factor')
 }verified.add(s)}
for(const s of payload.primes)prime(BigInt(s));return {primes:payload.primes,certified_distinct_primes:verified.size,trial_limit:1000000};}

console.log(JSON.stringify(verify(JSON.parse(readFileSync(process.argv[2],'utf8'))),null,2));
