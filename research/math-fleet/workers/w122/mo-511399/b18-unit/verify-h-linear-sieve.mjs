import {readFileSync} from 'node:fs';
function verify(cert) {
 const g=(a,b)=>b?g(b,a%b):a;
 const prime=p=>{for(let z=2;z*z<=p;z++)if(p%z===0)return false;return p>1;};
 const modpow=(a,e,p)=>{let s=1n;while(e){if(e%2n)s=s*a%p;a=a*a%p;e>>=1n;}return s;};
 function mul(a,b,p){return [(a[0]*b[0]+321n*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p];}
 function pow(a,e,p){let s=[1n,0n];while(e){if(e%2n)s=mul(s,a,p);a=mul(a,a,p);e>>=1n;}return s;}
 let M=1n,tests=0;for(const {M:claimed,q,gain,parts} of cert){if(M!==BigInt(claimed))throw Error('induction');let indices=Array.from({length:q},(_,i)=>i);
 for(const [p0] of parts){if(!prime(p0))throw Error('nonprime');const p=BigInt(p0),step=pow([215n,12n],4n*M,p),per=pow(step,BigInt(q),p);if(per[0]!==1n||per[1]!==0n)throw Error('period');const z=indices.filter(j=>{const [a,b]=pow(step,BigInt(j),p),x=(720n*a+12840n*b+241n)%p;return x===0n||modpow(x,(p-1n)/2n,p)===1n;});indices=z;tests++;}
 if(!indices.includes(0)||indices.reduce(g,q)!==gain)throw Error('divisibility');M*=BigInt(gain);}
 if(M<=10n**180n)throw Error('final bound');return {product:String(M),stages:cert.length,tests};}
const cert=JSON.parse(readFileSync(new URL('./h-linear-sieve.json',import.meta.url),'utf8'));
console.log(JSON.stringify(verify(cert)));
