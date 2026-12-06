// Exact regression for PrimeRadixConditionalMixing.md (node >=18).
const assert = (x,m) => { if(!x) throw Error(m); };
let seed=314159265;
function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
function b3(a){let s=new Set(); for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let t=a[i]+a[j]+a[k];if(s.has(t))return false;s.add(t);}return true;}
function greedy(n){let a=[0];while(a.length<n){let x=a.at(-1)+1+rnd(11);while(!b3([...a,x]))x++;a.push(x);}return a;}
function prime(q){if(q<2)return false;for(let i=2;i*i<=q;i++)if(q%i===0)return false;return true;}
function mod(x,q){return (x%q+q)%q;}
function counts(a,w,b,v,sgn){let c=new Map();for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){let z=a[i]+sgn*b[j];c.set(z,(c.get(z)||0n)+w[i]*v[j]);}return c;}
function triple(a,w){let c=new Map();for(let i=0;i<a.length;i++)for(let j=0;j<a.length;j++)for(let k=0;k<a.length;k++){let z=a[i]+a[j]+a[k];c.set(z,(c.get(z)||0n)+w[i]*w[j]*w[k]);}return c;}
function residue(c,q){let h=Array(q).fill(0n);for(let [z,v] of c)h[mod(z,q)]+=v;return h;}
function sq(h){return h.reduce((s,x)=>s+x*x,0n);}
function E(c,d,q){let h=residue(c,d*q),l=residue(c,d);let e=BigInt(d*q)*sq(h)-BigInt(d)*sq(l);assert(e>=0n,"nonnegative");let direct=h.reduce((s,x,i)=>s+(BigInt(q)*x-l[i%d])**2n,0n);assert(BigInt(q)*e===BigInt(d)*direct,"conditional discrepancy identity");return e;}
let rows=[...Array.from({length:28},(_,i)=>greedy(5+i%9)),...([5,7,11,13,17,19,23,29,31].map(p=>Array.from({length:p},(_,x)=>x+3*p*(x*x%p)+9*p*p*(x*x*x%p))))];
let totals={rows:rows.length,configurations:0,primes:0,conditional_identities:0,holder:0,mixed:0,separation:0,sampling:0};
for(let i=0;i<rows.length;i++){
 let a=rows[i],b=rows[(i+9)%rows.length].map(x=>x+21);
 assert(b3(a)&&b3(b),"B3");
 let w=a.map(()=>BigInt(1+rnd(5))),v=b.map(()=>BigInt(1+rnd(5)));
 let A=counts(a,w,a,w,1),Ar=counts(a,w,a,w,-1),B=counts(b,v,b,v,1),T=triple(a,w),U=triple(b,v),M=counts(a,w,b,v,1),Mr=counts(a,w,b,v,-1);
 let sw=sq(w),sv=sq(v),N=a.at(-1)-a[0],Nb=b.at(-1)-b[0];
 assert(sq([...T.values()])<=6n*sw**3n,"weighted sixth");assert(sq([...U.values()])<=6n*sv**3n,"weighted sixth");
 for(let j=0;j<12;j++){
  let d=1+rnd(9),Q=2+rnd(28),qs=Array.from({length:Q+1},(_,k)=>Q+k).filter(q=>prime(q)&&d%q);
  if(!qs.length)continue;totals.configurations++;let sumA=0n,sumB=0n,fr=[];
  for(let q of qs){totals.primes++;
   let e=E(A,d,q),er=E(Ar,d,q),f=E(B,d,q),t=E(T,d,q),u=E(U,d,q),g=E(M,d,q),gr=E(Mr,d,q);totals.conditional_identities+=7;
   assert(e===er&&g===gr,"signed Parseval equality");
   assert(e**3n<=BigInt(d*(q-1))*t*t,"Holder A");assert(f**3n<=BigInt(d*(q-1))*u*u,"Holder B");totals.holder+=2;
   assert(g*g<=e*f,"mixed Cauchy");totals.mixed++;
   sumA+=t;sumB+=u;
   for(let z=0;z<d*q;z++)if(z%q)fr.push([z,d*q]);
  }
  fr.sort((x,y)=>x[0]*y[1]-y[0]*x[1]);
  for(let k=0;k<fr.length;k++){let [x,h]=fr[k],[y,l]=fr[(k+1)%fr.length];let gap=y*h-x*l+(k===fr.length-1?h*l:0);assert(gap*4*d*Q*Q>=h*l,"rational separation");totals.separation++;}
  assert(sumA<=6n*BigInt(4*d*Q*Q+40*N)*sw**3n,"separated sample A");assert(sumB<=6n*BigInt(4*d*Q*Q+40*Nb)*sv**3n,"separated sample B");totals.sampling+=2;
 }
}
console.log(JSON.stringify(totals));
