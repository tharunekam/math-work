// Run: node two-exception-primitive-characteristics.mjs two-exception-prime-support.mjs two-weighted-exceptions.mjs two-exception-characteristic-costs.json two-exception-prime-support-results.json two-exception-localized-fibers.json two-exception-census.json at-least-two-exceptional.json coupled-ternary-towers.json doubled-prime-power-towers.json two-exception-primitive-certificates.json
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
function lucasRing(a,e,n){const mod=x=>(x%n+n)%n;function mul(X,Y){const [u,v]=X,[s,t]=Y;return [mod(u*s-v*t),mod(u*t+v*s+a*v*t)]}let r=[1n,0n],b=[0n,1n];for(;e;e/=2n,b=mul(b,b))if(e%2n)r=mul(r,b);return r};function lucasNorm(a,row,n){const x=(row[0]-1n+n)%n,y=row[1];return (x*x+a*x*y+y*y)%n}

function validateSupport(packet){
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
 const fib=[0n,1n];for(let i=2;i<=6*Math.max(...packet.rows.map(x=>x.d))+1;i++)fib.push(fib[i-1]+fib[i-2]);
 function G(d){return gcd(fib[6*d],fib[6*d+1]-1n)}
 const checked=[],partial=[];for(const {d,exact} of packet.rows){
  if(seen.has(d))throw Error('repeated order');seen.add(d);let rem=G(d),tmp=d;
  for(const q of [2,3,5,7])if(d%q===0){const old=G(d/q);for(let g=gcd(old,rem);g!==1n;g=gcd(old,rem))rem/=g;while(tmp%q===0)tmp/=q}
  if(tmp!==1)throw Error('unsupported normalized order');
  for(const [ss,T] of exact){const p=BigInt(ss);prime(p);if(rem%p!==0n)throw Error('not a primitive divisor');while(rem%p===0n)rem/=p;
   let a=1n,b=1n,t=1;for(;t<=6*d;t++){if(a===0n&&b===1n)break;[a,b]=[b,(a+b)%p]}if(t!==T||BigInt(t)/gcd(BigInt(t),6n)!==BigInt(d))throw Error('incorrect true period')
  }
  if(rem===1n)checked.push({d,exact});else partial.push({d,exact,residual:String(rem)})
 }
 return {checked,partial}
}
function convolutionCost(p,T,census,one,ternary,odd,bits=16){
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,gcd=(a,b)=>b?gcd(b,a%b):a;
 const n=T/gcd(T,12),B=n&-n,P=BigInt(p),H=1<<bits,M=H-1;
 if(B<=1||16*n*n>=2**32)throw Error('outside global-convolution range');
 const f=[0n,1n];for(let k=2;k<12*n;k++)f.push((f[k-1]+f[k-2])%P);
 const ac=Array.from({length:4},()=>new Uint32Array(H));const mask=BigInt(M);
 for(let h=0;h<6;h++)for(let i=0;i<n;i++){const x=f[2*h+12*i],j=Number(h%3!==0);ac[j][Number(x&mask)]++;ac[2+j][Number(x*x%P&mask)]++}
 const pack=a=>{const s=Array(H);for(let i=0;i<H;i++)s[H-1-i]=a[i].toString(16).padStart(8,'0');return BigInt('0x'+s.join(''))};
 const [X0,X1,Y0,Y1]=ac.map(pack),wrap=(1n<<(32n*BigInt(H)))-1n,shift=Number(P&mask);
 const tabs=[{...ternary.joint,den:6561},...odd.joint],odds=[S,S];for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(h%3===0&&g%3===0)continue;const k=Number((h%3)*(g%3)!==0),ci=6*h+g;let rho=S;
 for(const [j,q] of [3,5,7].entries())if(n%q===0){const v=tabs[j],s=BigInt(census.survival[j+1])+BigInt(v.cells[ci][0]-v.lower)*S/BigInt(v.den);rho=rho*s/S}odds[k]=min(odds[k],rho)}
 return [X0*Y1+X1*Y0,X1*Y1].map((raw,k)=>{
 const string=(raw%wrap).toString(16).padStart(8*H,'0'),hist=new Uint32Array(H);
 for(let j=0;j<H;j++)hist[H-1-j]=Number.parseInt(string.slice(8*j,8*j+8),16);
 const total=hist.reduce((a,b)=>a+b,0);if(total!==16*n*n)throw Error('packing carry');
 let best=0;for(let j=0;j<H;j++)best=Math.max(best,hist[j]+hist[(j+shift)&M]);
 return {upper:String(min(S,ceil(BigInt(best)*S**3n,16n*BigInt(n*n)*odds[k]*BigInt(one.dyadic_survival[k])))),peak:best}
 })
}
function run(primitiveSource,weighted,first,prior,local,census,original,ternary,odd,packet){
 const hash=s=>createHash('sha1').update('blob '+Buffer.byteLength(s)+'\0').update(s).digest('hex');
 if(hash(primitiveSource)!=='3494822dd398fa2518a9cfea9bcfa01b898fd617'||hash(weighted)!=='38cdd9366b4fcf09af92a8bd4592814af35d31bb')throw Error('unrecognized source');
 const part=primitiveSource.slice(primitiveSource.indexOf('function rawCost('),primitiveSource.indexOf('function smallPeriods('));
 const rawCost=new Function(part+';return rawCost')();
 const sieve=new Function(primitiveSource.slice(primitiveSource.indexOf('function sievePairs('),primitiveSource.indexOf('function run(weighted,'))+';return sievePairs')();
 const verified=validateSupport(packet),old=new Set([...first.checked,...prior.extra,...prior.raw].map(x=>x.p)),results=[];
 for(const r of packet.rows)for(const [p,T] of r.exact)if(!old.has(p)){const f=r.d<=1200?rawCost:convolutionCost;results.push({d:r.d,p,T,bound:f(p,T,census,original,ternary,odd)})}
 const pack={checked:[...prior.complete_supports.map(d=>({d})),...verified.checked],partial:[]};
 const initial={...first,admitted:local.admitted,all:local.all,checked:first.checked.map(x=>local.prime_costs.find(v=>v.p===x.p)??x)};
 const result=sieve(weighted,initial,census,original,pack,prior.extra,[...prior.raw,...results],prior.small);
 return {...result,additional_partials:verified.partial.map(x=>[x.d,x.residual]),checks:results};
}
const fs=process.argv.slice(2).map(f=>readFileSync(f,'utf8'));console.log(JSON.stringify(run(fs[0],fs[1],...fs.slice(2).map(JSON.parse)),null,2));
