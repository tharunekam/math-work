// Run: node two-exception-large-residuals.mjs two-weighted-exceptions.mjs two-exception-certified-prime-pairs.json two-exception-primitive-characteristics.json two-exception-localized-fibers.json two-exception-prime-support-results.json two-exception-characteristic-costs.json two-exception-census.json at-least-two-exceptional.json coupled-ternary-towers.json doubled-prime-power-towers.json two-exception-large-residual-factors.json
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function sieveResiduals(packet,pairs,bits=36){
 const sparse=packet.additional_partials.filter(([d])=>pairs.some(z=>z.includes(d)));
 const B=2**bits,lo=1000001,ss=[];for(let n=2;n<=2000;n++)if(!ss.some(p=>n%p===0))ss.push(n);
 const rows=[];for(const [d,rs] of sparse){const R=BigInt(rs),D=(d%3===0?6:2)*d,sequences=[];
 for(const [start,split] of [[1,true],[D/2-1,false]]){
  const first=Math.ceil((lo-start)/D),last=Math.floor((B-start)/D),filters=[];
  for(const p of ss)if(D%p){let k=0;while((start%p+k*(D%p))%p!==0)k++;filters.push([p,k])}
  let witnesses=[],tested=0;const chunk=1<<19;for(let j=first;j<=last;j+=chunk){const count=Math.min(chunk,last-j+1),bad=new Uint8Array(count);
   for(const [p,k] of filters){let off=(k-j%p+p)%p;for(;off<count;off+=p)bad[off]=1}
   for(let i=0;i<count;i++)if(!bad[i]){const n=start+D*(j+i),sq=n%5===1||n%5===4;if(sq!==split)continue;tested++;if(R%BigInt(n)===0n)witnesses.push(String(n))}
  }
  sequences.push({start,first,last,tested,witnesses})
 }
 rows.push({d,D,residual:rs,sequences})
 }return {input_from:lo,max:B,rows};
}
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
function conditionalPairs(weighted,one,census,tern,odd,charCost,primeCost,localized,primitive,prior,eligible){
 const Z=1n<<60n,min=(a,b)=>a<b?a:b,ceil=(a,b)=>(a+b-1n)/b,gcd=(a,b)=>b?gcd(b,a%b):a;
 const code=weighted.slice(weighted.indexOf('const S='),weighted.indexOf(' const left=[]'))+'return (n,p)=>{const e=entry(n);const c=ids.map(js=>upper(js.reduce((z,i)=>z*e.H[i],1),p,js.includes(0)&&e.delta[0]>0));return price({...e,caps:c,best:null}).upper}};return work';
 const builder=new Function(code)(),by=new Map,set=new Set(primitive.complete_supports);
 const reg=(d,p)=>{if(!by.has(d))by.set(d,new Map);if(!by.get(d).has(p))by.get(d).set(p,{p});return by.get(d).get(p)};
 for(const x of [...charCost.checked,...primeCost.extra])reg(x.d,x.p).base=x.bound.map(a=>BigInt(a.upper));
 for(const x of [...primeCost.raw,...primitive.checks]){const g=reg(x.d,x.p);g.peak=x.bound.map(a=>BigInt(a.peak));g.known=x.bound.map(a=>BigInt(a.upper));g.O=x.T/gcd(x.T,12)}
 for(const x of localized.prime_costs)reg(x.d,x.p).conditional=x.bound.map(a=>a.conditional.map(BigInt));
 for(const x of primeCost.small)for(const [p,T] of x.exact)reg(x.d,p);
 const qs=[3,5,7],tabs=[{...tern.joint,den:6561},...odd.joint],factory=new Map,rel=new Map;
 function calc(d,k,j){const beta=BigInt(one.dyadic_survival[k])+BigInt(localized.binary_prefix_lower[k][j]-1112)*Z/4096n,cache=beta+':'+d;
  if(!factory.has(String(beta))){const w=builder({...census,survival:[String(beta),...census.survival.slice(1)]},{});factory.set(String(beta),{w,bound:new Map})}
  const {w,bound}=factory.get(String(beta));
  function generic(d,p){const key=d+'|'+p;if(!bound.has(key))bound.set(key,w(d,Number(p)));return bound.get(key)}
  const list=[];for(const x of by.get(d)?.values()??[]){const p=BigInt(x.p),pp=p>1000000000000n?1000000000000n:p;let best=generic(d,pp);
   if(x.base)best=min(best,x.base[k]);if(x.conditional)best=min(best,x.conditional[k][j]);
   if(x.peak){best=min(best,x.known[k]);let mu=Z;const key=x.O+'|'+k;if(!rel.has(key)){for(let h=0;h<6;h++)for(let g=0;g<6;g++){
    if((h%3===0&&g%3===0)||Number((h%3)*(g%3)!==0)!==k)continue;let s=Z;for(let i=0;i<3;i++)if(x.O%qs[i]===0){const tab=tabs[i],z=BigInt(census.survival[i+1])+BigInt(tab.cells[h*6+g][0]-tab.lower)*Z/BigInt(tab.den);s=s*z/Z}mu=min(mu,s)}rel.set(key,mu)}mu=rel.get(key);
    best=min(best,ceil(x.peak[k]*Z**3n,16n*BigInt(x.O)**2n*mu*beta))}
   list.push([x.p,best])}
  if(!set.has(d))list.push([null,generic(d,68719476737n)]);return list
 }
 const admitted=[],detail=[];for(const [a,b] of prior){const par=[0,0],picks=[null,null];for(let k=0;k<2;k++)for(let j=0;j<483;j++){const A=calc(a,k,j).filter(x=>!eligible||x[0]===eligible),B=calc(b,k,j);let witness=null;
  for(const [x,h] of A){for(const [y,g]of B)if((x===null||x!==y)&&h+g>=Z){witness=[x,y];break}if(witness)break}
  if(witness){par[k]++;if(!picks[k])picks[k]=[j,...witness]}}
 detail.push({pair:[a,b],signature_counts:par,examples:picks});if(par[0]||par[1])admitted.push([a,b])
 }
 return {input:prior.length,remaining:admitted.length,detail,admitted}
}
function run(weighted,prior,primitive,localized,primeCost,charCost,census,one,tern,odd,packet){
 const id=createHash('sha1').update('blob '+Buffer.byteLength(weighted)+'\0').update(weighted).digest('hex');if(id!=='38cdd9366b4fcf09af92a8bd4592814af35d31bb')throw Error('unknown weighted source');
 const checked=validateSupport(packet),sieve=sieveResiduals(primitive,prior.admitted,36);
 const labels=new Map(packet.rows.map(x=>[x.d,new Set(x.exact.map(y=>y[0]))]));
 for(const row of sieve.rows)for(const s of row.sequences)for(const w of s.witnesses)if(!labels.get(row.d)?.has(w))throw Error('unresolved small divisor');
 const extra=packet.added.map(([d,p,T])=>{const z=packet.rows.find(x=>x.d===d);if(!z?.exact.some(([a,t])=>a===p&&t===T))throw Error('unverified actual characteristic');return {d,p,T,bound:convolutionCost(p,T,census,one,tern,odd)}});
 const table={...primitive,complete_supports:[...new Set([...primitive.complete_supports,...checked.checked.map(x=>x.d)])],checks:[...primitive.checks,...extra]};
 const args=[weighted,one,census,tern,odd,charCost,primeCost,localized,table],result=conditionalPairs(...args,prior.admitted),by_small=[];
 for(const [d,p] of [[12,'107'],[15,'181'],[15,'541'],[20,'41'],[20,'2521']]){
 const sets=result.admitted.filter(([a])=>a===d);by_small.push({d,p,possible:conditionalPairs(...args,sets,p).admitted})}
 return {input:prior.remaining,remaining:result.remaining,admitted:result.admitted,surviving_signatures:result.detail,by_small,complete_supports:table.complete_supports,large_factor_costs:extra,primitive_scan:sieve};
}
const fs=process.argv.slice(2).map(f=>readFileSync(f,'utf8'));console.log(JSON.stringify(run(fs[0],...fs.slice(1).map(JSON.parse)),null,2));
