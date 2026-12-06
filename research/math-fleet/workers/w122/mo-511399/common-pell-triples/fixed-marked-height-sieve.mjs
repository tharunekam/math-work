function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }
function allRegularDP(first,last) {
 const keep=new Map();let divisors=0,pairs=0,admissible=0,regular=0,marked5=0;
 function factors(x,out,expo=1){for(let p=2;p*p<=x;p+=p===2?1:2){let e=0;while(x%p===0){x/=p;e++}if(e)out.set(p,(out.get(p)||0)+expo*e)}if(x>1)out.set(x,(out.get(x)||0)+expo)}
 for(let n=first;n<=last;n++)for(const eps of [-1,1]){
   const A=BigInt(n),E=BigInt(eps),ps=new Map([[2,1]]);factors(n,ps,2);factors(Math.abs(2*eps*n-3),ps);
   const ds=[1];for(const [p,e] of ps){let init=ds.slice(),pk=1;for(let j=1;j<=e;j++){pk*=p;for(const d of init)ds.push(d*pk)}}
   for(const D of ds)for(const orientation of [-1,1]){
    const l=D*orientation;divisors++;
    if(!Number.isSafeInteger(l))throw Error('unsafe divisor');
    const r0=l-n+eps;
    if(r0===0||Math.abs(r0)===1||(r0%n)*(r0%n)%n!==1%n)continue;
    const r=BigInt(r0),U=(r*r-1n)/A;
    if(U===A)continue;pairs++;
    const B=A+U+2n*r,V=4n*r*(A+r)*(U+r);
    if(B<=0n||V<=0n||new Set([A,U,B,V]).size!==4)continue;
    const w=2n*r*(r+U)-1n,C=U+V+2n*E*w;
    if(C<=A||C<=B||A===B)continue;admissible++;
    const g=gcd(gcd(A,B),C),num=2n*g*w,L=BigInt(l);
    if(num%L)continue;
    const R=num/L,x1=U*g,x2=V*g;if(R<=0n||R===x1||R===x2)continue;
    const abc=[A/g,B/g,C/g].sort((p,z)=>p<z?-1:p>z?1:0),marks=[x1,x2,R],key=abc.join(',');
    if((C-A-B)*g!==R*A*B||w*w!==1n+U*V)throw Error("regular certificate");
    for(const x of marks)if(!square(abc.reduce((s,b)=>s*(1n+b*x),1n)))throw Error('bad source mark');
    let old=keep.get(key);if(!old){old={abc:abc.map(String),marks:new Set(),src:[n,String(U),String(r),eps]};keep.set(key,old)}
    for(const x of marks)old.marks.add(String(x));regular++;
   }
 }
 for(const x of keep.values())x.marks=[...x.marks];
 return {first,last,divisors,pairs,admissible,regular,rows:[...keep.values()]};
}function allByMarked(first,last){
 const keep=new Map();let divisors=0,rootCandidates=0,eligible=0,observed=0,exceptional=0;
 const small=[64,63,65,11,13,17,19].map(m=>[m,new Set(Array.from({length:m},(_,i)=>i*i%m))]);
 function fac(n,f){n=Math.abs(n);for(let p=2;p*p<=n;p+=p===2?1:2){let e=0;while(n%p===0){n/=p;e++}if(e)f.set(p,(f.get(p)||0)+e)}if(n>1)f.set(n,(f.get(n)||0)+1)}
 function accept(n,eps,rr){
  const U=BigInt(n),e=BigInt(eps),r=BigInt(rr);if((r*r-1n)%U)return;
  const A=(r*r-1n)/U;if(A<1n||A===U)return;
  const B=A+U+2n*r,V=4n*r*(A+r)*(U+r),L=A+r-e;
  if(B<=0n||V<=0n||!L||new Set([A,U,B,V]).size!==4)return;
  const w=2n*r*(r+U)-1n,C=U+V+2n*e*w;
  if(C<=A+B)return;eligible++;
  const g=gcd(gcd(A,B),C);if(2n*g*(2n*e*U+1n)%L)return;
  const R=4n*g*U+2n*g*(2n*e*U+1n)/L;
  if(R===g*U||R===g*V)return;
  const abc=[A/g,B/g,C/g].sort((x,y)=>x<y?-1:x>y?1:0),ks=[g*U,g*V,R],key=abc.join(',');
  if(R*A*B!==(C-A-B)*g||ks.some(x=>!square(abc.reduce((v,a)=>v*(1n+a*x),1n))))throw Error("fixed U certificate");
  let target=keep.get(key);if(!target){target={abc:abc.map(String),marks:new Set(),src:[String(A),n,String(r),eps]};keep.set(key,target)}
  for(const x of ks)target.marks.add(String(x));observed++;
 }
 for(let n=first;n<=last;n++)for(const eps of [-1,1]){
  if(n===2){for(let r=-42;r<=40;r++){exceptional++;accept(n,eps,r)}continue}
  const primes=new Map([[2,1]]);for(const x of [n-2,n+2,2*eps*n+1])fac(x,primes);
  const ds=[1];for(const [p,e]of primes){const prev=ds.slice();let power=1;for(let j=1;j<=e;j++){power*=p;for(const d of prev)ds.push(d*power)}}
  for(const d of ds)for(const sign of [-1,1]){
   const L=sign*d;divisors++;if(!Number.isSafeInteger(L))throw Error("unsafe divisor");
   if(L<-(n+4))continue;
   if(small.some(([m,qr])=>{const nm=n%m;return !qr.has(((nm*nm+4*nm*((L%m)+eps)+4)%m+m)%m)}))continue;
   const U=BigInt(n),disc=U*U+4n*U*(BigInt(L)+BigInt(eps))+4n;
   if(disc<0n)continue;const t=isqrt(disc);if(t*t!==disc||(t-U)%2n)continue;
   for(const s of [1n,-1n]){if(!t&&s<0n)continue;rootCandidates++;accept(n,eps,(s*t-U)/2n)}
  }
 }
 for(const v of keep.values())v.marks=[...v.marks];return {first,last,divisors,exceptional,rootCandidates,eligible,observed,rows:[...keep.values()]};
}
const earlier=new Set(allRegularDP(1,20000).rows.map(r=>r.abc.join(',')));
const q=allByMarked(1,30000),c=q.rows.filter(r=>!earlier.has(r.abc.join(',')));
const other=c.filter(r=>{const a=BigInt(r.src[0]),u=BigInt(r.src[1]); return ![9n*u+6n,9n*u-6n,16n*u+8n,16n*u-8n].includes(a)});
console.log(JSON.stringify({first:1,last:30000,divisors:q.divisors,exceptional:q.exceptional,rootCandidates:q.rootCandidates,eligible:q.eligible,observed:q.observed,unique:q.rows.length,outsideEarlier:c.length,outsideCanonicalAffine:other},null,2));
