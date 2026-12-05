// Run: node two-exception-prime-support.mjs two-weighted-exceptions.mjs two-exception-characteristic-costs.mjs two-exception-characteristic-costs.json two-exception-census.json at-least-two-exceptional.json coupled-ternary-towers.json doubled-prime-power-towers.json two-exception-prime-support.json
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function validateSupport(packet){
 const X=1000000,flags=new Uint8Array(X+1),primes=[];for(let p=2;p<=X;p++)if(!flags[p]){primes.push(p);if(p*p<=X)for(let j=p*p;j<=X;j+=p)flags[j]=1}
 const seen=new Set,verified=new Set;function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function pow(a,k,n){let r=1n;while(k){if(k&1n)r=r*a%n;a=a*a%n;k>>=1n}return r}
 function prime(n){const s=String(n);if(verified.has(s))return;
 if(n<2n)throw Error('too small');if(n<=BigInt(X)**2n){for(const p of primes){const q=BigInt(p);if(q*q>n)break;if(n%q===0n)throw Error('factor found')}}
 else {const f=packet.pocklington[s];if(!f)throw Error('missing primality certificate');const used=new Set;let F=1n;
  for(const [ss,e,aa] of f){const q=BigInt(ss),a=BigInt(aa);if(q>=n||q<2n||used.has(ss)||e<1||!Number.isSafeInteger(e))throw Error('invalid Pocklington node');used.add(ss);prime(q);F*=q**BigInt(e);if((n-1n)%F!==0n||pow(a,n-1n,n)!==1n||gcd(pow(a,(n-1n)/q,n)+n-1n,n)!==1n)throw Error('invalid Pocklington certificate')}
  if(F*F<=n)throw Error('Pocklington factor too small')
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
function rawCost(p,T,census,one,Tern,Odd){
 const Z=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,gcd=(a,b)=>b?gcd(b,a%b):a;
 const P=BigInt(p),O=T/gcd(T,12),B=O&-O,fn=BigInt(O),qs=[3,5,7],sf=census.survival.map(BigInt);
 const tables=[{...Tern.joint,den:6561},...qs.slice(1).map(q=>Odd.joint.find(x=>x.q===q))];
 const F=[0n,1n];for(let i=2;i<12*O;i++)F.push((F[i-1]+F[i-2])%P);
 const direct=P<262144n,sz=direct?Number(P):262144,mask=sz-1,shift=direct?0:Number(P&BigInt(mask));
 const X=[],Y=[];for(let h=0;h<6;h++){X.push([]);Y.push([]);for(let i=0;i<O;i++){const z=F[2*h+12*i];X[h].push(Number(direct?z:z&BigInt(mask)));const a=z*z%P;Y[h].push(Number(direct?a:a&BigInt(mask)))}}
 const hist=[new Uint32Array(sz),new Uint32Array(sz)],maxLocal=[0n,0n],minOdds=[Z,Z];const n2=O*O;
 const lasthist=new Uint32Array(sz),touched=[];
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){
  if(h%3===0&&g%3===0)continue;const k=Number((h%3)*(g%3)!==0),ci=6*h+g;let rho=Z;
  for(let j=0;j<3;j++)if(O%qs[j]===0){const r=tables[j],lower=sf[j+1]+BigInt(r.cells[ci][0]-r.lower)*Z/BigInt(r.den);rho=rho*lower/Z}
  minOdds[k]=min(minOdds[k],rho);
  const a=X[h],b=Y[g];for(const i of a)for(const j of b){let n=i+j;if(direct){if(n>=sz)n-=sz}else n&=mask;if(!lasthist[n])touched.push(n);lasthist[n]++}
  let best=0;for(const n of touched){hist[k][n]+=lasthist[n];const val=direct?lasthist[n]:lasthist[n]+Math.max(lasthist[(n+shift)&mask],lasthist[(n-shift)&mask]);best=Math.max(best,val)}
  const local=ceil(BigInt(best)*Z*Z,BigInt(n2)*rho);if(local>maxLocal[k])maxLocal[k]=local;
  for(const n of touched)lasthist[n]=0;touched.length=0
 }
 return hist.map((row,k)=>{let best=0;for(let i=0;i<sz;i++){const a=direct?row[i]:row[i]+row[(i+shift)&mask];if(a>best)best=a}
  const b=ceil(BigInt(best)*Z**3n,16n*fn**2n*minOdds[k]*BigInt(one.dyadic_survival[k]));
  return {upper:String(min(Z,B===1?min(maxLocal[k],b):b)),peak:best}
 })
}
function smallPeriods(limit,rows){
 const max=2*(limit+1),spf=new Uint32Array(max+1);for(let q=2;q<=max;q++)if(!spf[q]){spf[q]=q;if(q*q<=max)for(let j=q*q;j<=max;j+=q)if(!spf[j])spf[j]=q}
 function state(k,p){let x=0,y=1;for(const bit of k.toString(2)){const u=(x*((2*y-x+p)%p))%p,v=(x*x+y*y)%p;if(bit==='0'){x=u;y=v}else{x=v;y=(u+v)%p}}return x===0&&y===1}
 const gcd=(a,b)=>b?gcd(b,a%b):a,by=new Map(rows.map(n=>[n,[]]));for(let p=3;p<=limit;p+=2){
  if(spf[p]!==p||p===5)continue;let t=p%5===1||p%5===4?p-1:2*(p+1),j=t;if(!state(t,p))throw Error('incorrect period multiple');
  while(j>1){const f=spf[j];while(j%f===0)j/=f;while(t%f===0&&state(t/f,p))t/=f}
  const d=t/gcd(t,6);if(by.has(d))by.get(d).push([String(p),t])
 }return [...by].map(([d,exact])=>({d,exact}));
}
function sievePairs(source,prior,census,original,pack,extra,raw,small){
 const S=1n<<60n,min=(a,b)=>a<b?a:b,cat=new Map,complete=new Set([...original.checked_factorizations,...pack.checked].map(x=>x.d));
 const make=new Function(source.slice(source.indexOf('const S='),source.indexOf(' const left=[]'))+'return (n,p)=>{const e=entry(n);const c=ids.map(js=>upper(js.reduce((z,i)=>z*e.H[i],1),p,js.includes(0)&&e.delta[0]>0));return price({...e,caps:c,best:null}).upper}};return work')()(census,{});
 for(const data of [...prior.checked,...extra,...raw]){if(!cat.has(data.d))cat.set(data.d,new Map);cat.get(data.d).set(data.p,data.bound.map(t=>BigInt(t.upper)))}
 for(const s of small){if(!cat.has(s.d))cat.set(s.d,new Map);for(const [p,t] of s.exact)if(!cat.get(s.d).has(p))cat.get(s.d).set(p,[S,S])}
 const cached=new Map;function characteristic(d){if(cached.has(d))return cached.get(d);const out=[];for(const [p,h] of cat.get(d)??[]){const generic=make(d,Number(BigInt(p)>1000000000000n?1000000000000n:BigInt(p)));out.push({p,v:h.map(z=>min(z,generic))})}
  if(!complete.has(d)){const bound=make(d,1000001);out.push({p:null,v:[bound,bound]})}cached.set(d,out);return out}
 const admitted=[];for(const [a,b] of prior.admitted){const A=characteristic(a),B=characteristic(b);if(A.some(x=>B.some(y=>(!x.p||x.p!==y.p)&&x.v.some((v,i)=>v+y.v[i]>=S))))admitted.push([a,b])}
 const summary=xs=>[xs.length,xs.reduce((a,z)=>Math.max(a,z[0]),0),xs.reduce((a,z)=>Math.max(a,z[1]),0)];
 return {input:prior.all[0],complete_supports:[...complete].sort((a,b)=>a-b),extra_exact_characteristics:extra.length,extra_histogram_characteristics:raw.length,all:summary(admitted),with_seven:summary(admitted.filter(([a])=>a%7===0)),without_seven:summary(admitted.filter(([a])=>a%7)),admitted}
}
function run(weighted,exactSource,prior,census,original,ternary,odd,packet){
 const hash=s=>createHash('sha1').update('blob '+Buffer.byteLength(s)+'\0').update(s).digest('hex');
 if(hash(weighted)!=='38cdd9366b4fcf09af92a8bd4592814af35d31bb'||hash(exactSource)!=='7ff3171a3a4d0e3fe41c546294833001e018389c')throw Error('source mismatch');
 const pack=validateSupport(packet),selected=pack.checked.filter(x=>x.d<=150&&x.d!==105);
 const decl=exactSource.slice(exactSource.indexOf('function run('),exactSource.indexOf('const args=process.')).replace('const supports=[...one.checked_factorizations,...(extra??[])]','const supports=extra');
 const replay=new Function('createHash','Buffer',decl+';return run')(createHash,Buffer);
 const extra=[];for(const row of selected)extra.push(...replay(weighted,{admitted:[],all:[0]},census,original,ternary,odd,[row]).checked);
 const seen=new Set(extra.map(x=>x.p)),raw=[];for(const row of [...pack.checked,...pack.partial])for(const [p,T] of row.exact)if(!seen.has(p))raw.push({d:row.d,p,T,bound:rawCost(p,T,census,original,ternary,odd)});
 const small=smallPeriods(1000000,[...new Set(prior.admitted.flat())].sort((a,b)=>a-b));
 const result=sievePairs(weighted,prior,census,original,pack,extra,raw,small);
 return {...result,partial_support_residuals:pack.partial.map(x=>[x.d,x.residual]),small,extra,raw};
}
const files=process.argv.slice(2).map(f=>readFileSync(f,'utf8'));console.log(JSON.stringify(run(files[0],files[1],...files.slice(2).map(JSON.parse)),null,2));
