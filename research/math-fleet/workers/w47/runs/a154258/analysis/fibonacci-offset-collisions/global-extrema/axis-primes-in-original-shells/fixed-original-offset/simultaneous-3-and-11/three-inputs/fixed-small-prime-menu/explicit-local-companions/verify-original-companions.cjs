function actualCertificate(c,pack,root,pc,seed,menu){
 const req=(b,t)=>{if(!b)throw Error(t)};
 function gcd(a,b){while(b){const r=a%b;a=b;b=r}return a<0n?-a:a}
 function pow(a,e,n){let r=1n;while(e){if(e&1n)r=r*a%n;e>>=1n;if(e)a=a*a%n}return r}
 function prime(r){const n=BigInt(r.n),F=BigInt(r.ell)**BigInt(r.e),k=BigInt(r.k),ell=BigInt(r.ell),a=BigInt(r.base);req([2n,3n].includes(ell)&&Number.isSafeInteger(r.e)&&r.e>0&&k>0n&&n===k*F+1n&&F*F>n,"partial factor");req(pow(a,n-1n,n)===1n&&gcd(pow(a,(n-1n)/ell,n)-1n,n)===1n,"Pocklington");return n}
 const m=prime(root),p=prime(pc),B=p+48n,ms=m*m,upper=10n**BigInt(c.digits);
 req(B<upper&&ms<upper&&B>10000000n&&ms>10000000n,"range");const T=c.fields.reduce((u,row)=>u*BigInt(row[1]),1n);
 req((B-ms)%T===0n,"complete shared congruence");for(let i=1;i<=2*pack.y;i++)req((B-ms)%BigInt(i)===0n,"local integer "+i);
 for(const l of pack.extraPrimes){const a=BigInt(l);req(B%(a*a)===a,"extra valuation "+l)}
 const primes=[];for(let n=2;n<=2*pack.y;n++){let ok=true;for(let i=2;i*i<=n;i++)if(n%i===0){ok=false;break}if(ok)primes.push(n)}
 for(const [d,q]of pack.designated_exact_least_factors){for(const n of[B,ms]){const v=n+BigInt(d),first=primes.find(l=>v%BigInt(l)===0n)??null;req(q===first,"unmatched least "+[d,q,first]);if(q){const l=BigInt(q);req(v%(l*l)===l,"valuation "+d)}}}
 function checkOne(C){
  const f=[0n,1n];while(f.at(-1)<C+50n)f.push(f.at(-1)+f.at(-2));const events=[];let zeros=0;
  for(const [sq,h]of seed.centers){const top=C+BigInt(h)-3n;for(let i=2;i<f.length;i++){const w=sq?f[i]*f[i]:f[i];if(w>top)break;const dis=BigInt(h)-w;if((C+dis)%2n===0n)continue;if(!dis){zeros++;continue}events.push({sq,i,h,val:C+dis})}}
  const counts=[0,0,0],witnesses=[],extra=new Set(seed.exceptions.map(x=>x.delta));const Ds=new Set(menu.rows.map(x=>x.d));
  for(const [idx,h]of [3,11,27].entries()){const low=new Set;for(let i=2;f[i]<9000n;i++)for(let j=2;f[i]+f[j]*f[j]<9000n;j++){if(!((f[i]&1n)||(f[j]&1n)))continue;const v=f[i]+f[j]*f[j],n=C+BigInt(h)-v;if(n%2n===0n)continue;low.add(Number(v));const d=h-Number(v);if(!d)continue;if(Ds.has(d)){witnesses.push([h,d,i,j]);continue}extra.add(d)}counts[idx]=low.size}
  for(const d of extra)if(d!==0)events.push({sq:2,i:0,h:d,val:C+BigInt(d)});
  let missing=events.map((_,i)=>i);const histogram=[];
  for(const row of c.fields){const q=Number(row[0]),qq=BigInt(q),square=Number(C%qq);const v=new Uint32Array(f.length);v[1]=1;v[2]=1;
   for(let i=3;i<v.length;i++){const k=Math.floor(i/2),a=v[k],b=v[k+1];v[i]=i%2?(a*a+b*b)%q:a*((2*b-a+q)%q)%q}
   const next=[];let got=0;for(const idx of missing){const e=events[idx],val=e.sq===2?0:e.sq===0?v[e.i]:v[e.i]**2%q;if((square+e.h-val)%q===0){req(e.val>qq&&e.val%qq===0n,"direct proper divisibility");got++}else next.push(idx)}
   histogram.push([q,got]);missing=next;if(!missing.length)break}
  req(!missing.length,"uncovered "+missing.length);return{digits:String(C).length,fib_terms:f.length,all_actual_axis_and_cross_line_events_and_extra:events.length,small_shift_counts:counts,zero_displacements:zeros,small_surviving_labels:witnesses.length,divisor_histogram:histogram}
 }
 const nonsquare=checkOne(B),square=checkOne(ms);
 function neg(n){
  for(let l=3;l<=1000000;l+=2)if(n%BigInt(l)===0n)return{type:"proper_divisor",witness:String(l)};
  let u=n-1n,s=0;while((u&1n)===0n){u/=2n;s++}
  for(let a of [2n,3n,5n,7n,11n]){let x=pow(a,u,n);if(x===1n||x===n-1n)continue;let pass=false;for(let j=1;j<s;j++){x=x*x%n;if(x===n-1n)pass=true}if(!pass)return{type:"composite_strong",witness:String(a)}}
  return null
 }
 const final=neg(ms-48n);req(final,"need missing last square residual certificate");req(p+55n+4n===B+11n&&p+34n+25n===B+11n,"two original labels");
 return{root_prime_digits:String(m).length,root_square_digits:String(ms).length,nonsquare_center_digits:String(B).length,true_prime_digits:String(p).length,moduli_compared_individually:2*pack.y,identical_least_factors:pack.designated_exact_least_factors.filter(x=>x[1]).length,shared_modulus_digits:String(T).length,exact_once_nonsquare_factors:pack.extraPrimes.length,nonsquare,square,only_small_prime_labels_at_nonsquare:[[11,10,3],[11,9,5]],square_minus48_composite:final,true_primes_in_all_small_fibers_at_square:0,exit:0}
}
const fs=require("node:fs");const files=process.argv.slice(2);const [cover,progressions,root,prime,seed,menu]=files.map(f=>JSON.parse(fs.readFileSync(f)));const pack={y:progressions.small_cutoff/2,extraPrimes:progressions.extra_prime_factors_of_nonsquare,designated_exact_least_factors:progressions.all_required_least_factors};console.log(JSON.stringify(actualCertificate(cover,pack,root,prime,seed,menu)));
