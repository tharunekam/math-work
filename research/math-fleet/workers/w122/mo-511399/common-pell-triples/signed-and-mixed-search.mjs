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
function sector(B,k,s) {
  if (B<2n || k<1n || s<k+2n || s*s!==1n+B*k*k) throw Error("invalid sector");
  const W=(B-1n)*k, u=(s-k)**2n-1n, v=(s+k)**2n-1n;
  if (u*v!==k*k*(W*W-4n)) throw Error("norm");
  return {B,k,s,W,u,v};
}
function coefficients({B,W},bound) {
  const out=[0n];
  for (let next of [1n,B]) {
    let prev=0n;
    while (next<=bound) {
      out.push(next);
      [prev,next]=[next,(W*W-2n)*next-prev+B+1n];
    }
  }
  return out.sort((a,b)=>a>b?1:a<b?-1:0);
}
function signedRootOrbit({B,k,W,u,v},bound) {
  const out=[0n];
  for (const sign of [-1n,1n]) {
    let p=1n,q=1n;
    for(;;) {
      const P=W*p+sign*(u/k)*q, Q=sign*(v/k)*p+W*q;
      if(P%2n||Q%2n) throw Error("nonintegral root");
      p=P/2n; q=Q/2n;
      if ((p*p-1n)%u) throw Error("nonintegral coefficient");
      const c=(p*p-1n)/u;
      if(q*q!==1n+v*c) throw Error("root norm");
      if(c>bound)break;
      out.push(c);
    }
  }
  return out.sort((a,b)=>a>b?1:a<b?-1:0);
}
function same(a,b) { return a.length===b.length&&a.every((x,i)=>x===b[i]); }
function weighted(a,b,k,r) {
  const W=(b-a)*k, u=(a+b)*k*k-2n*r*k,v=u+4n*r*k;
  if(a<=0n||a>=b||k<1n||r*r!==1n+a*b*k*k||W<=2n||u<=0n)throw Error("bad data");
  const top=r*u-k*(W-2n),bot=k*(W-2n)*u;
  const cap=top<=0n?0n:top/bot;
  return {a,b,k,r,W,u,v,cap};
}
function weightedOrbit(row,bound){
  const {a,b,k,r,W,u,v,cap}=row;
  const pool=new Set(),seeds=[];
  for(let c=0n;c<=cap;c++){
    let p0=isqrt(1n+u*c),q0=isqrt(1n+v*c);
    if(p0*p0!==1n+u*c||q0*q0!==1n+v*c)continue;
    seeds.push(c);
    for(const sign of [-1n,1n]){
      let p=p0,q=q0,curr=c,prev=c;
      for(let j=0;;j++){
        if(curr<=bound)pool.add(curr);
        if(curr>bound&&curr>prev)break;
        const P=W*p+sign*(u/k)*q,Q=W*q+sign*(v/k)*p;
        if(P%2n||Q%2n)throw Error("bad parity");
        p=P/2n;q=Q/2n;
        if((p*p-1n)%u)throw Error("bad chart");
        [prev,curr]=[curr,(p*p-1n)/u];
        if(curr<0n||q*q!==1n+v*curr)throw Error("norm mismatch");
      }
    }
  }
  return {seeds,values:[...pool].sort((a,b)=>a<b?-1:a>b?1:0)};
}
function squareDivisors(n,spf) {
  const factors=new Map();
  for(let v of [n-1,n+1])while(v>1){
    const p=spf[v];let e=0;
    while(v%p===0){v/=p;e++}
    factors.set(p,(factors.get(p)||0)+e);
  }
  let divisors=[1];
  for(const [p,e] of factors){const seed=divisors.slice();let v=1;for(let j=0;j<Math.floor(e/2);j++){v*=p;for(const x of seed)divisors.push(x*v)}}
  return divisors;
}
function sieve(N){
  const p=new Uint32Array(N+2);
  for(let i=2;i<=N+1;i++)if(!p[i]){
    p[i]=i;if(i*i<=N+1)for(let j=i*i;j<=N+1;j+=i)if(!p[j])p[j]=i;
  } return p;
}
function words(B,W,radius){
  let out=[1n,B],A=0n,a=1n,C=0n,c=B;
  for(let j=2;j<=radius;j++){
    const y=(W*W-2n)*a-A+B+1n,z=(W*W-2n)*c-C+B+1n;
    out.push(y,z);[A,a]=[a,y];[C,c]=[c,z];
  }return out;
}
function isProductSquare(a,b,c,x){
  const v=(1n+a*x)*(1n+b*x)*(1n+c*x);
  if(![0n,1n,4n,9n].includes(v&15n))return false;
  return square(v);
}
function search(N,lo=3,radius=3) {
  const spf=sieve(N), found=new Map();
  let parameters=0, triples=0, regs=0, diag=0, nonbaseline=0;
  for(let S=lo;S<=N;S++)for(const K of squareDivisors(S,spf)){
    const b0=(S*S-1)/(K*K); if(b0<2||S<K+2)continue;
    const B=BigInt(b0),k=BigInt(K),s=BigInt(S),row=sector(B,k,s),{W,u,v}=row;
    parameters++;
    const cs=words(B,W,radius), ws=[];
    for(let i=0;i<cs.length;i++)for(let j=i+1;j<cs.length;j++)for(let l=j+1;l<cs.length;l++){
      const a=cs[i],b=cs[j],c=cs[l],g=gcd(gcd(a,b),c);
      const num=g*(c-b-a),den=a*b;triples++;
      if(num<=0n||num%den!==0n)continue;
      const R=num/den,x1=g*u,x2=g*v;
      if(R===x1||R===x2)continue;
      const base=i===0&&j===1&&l===3;
      if(!base)nonbaseline++;
      ws.push({a:a/g,b:b/g,c:c/g,R,x1,x2,g,base,ij:[i,j,l]});regs++;
    }
    for(const {a,b,c,g,R,x1,x2,base,ij} of ws){
      const candidates=new Set([1n,2n,3n,4n,5n,6n,7n,8n,9n,10n,11n,12n,15n,16n,17n,19n,20n,24n,26n,32n]);
      for(const z of [B,k,s,W,k*k,W*W,B*B,B*k,k*s,s*s,...cs.slice(0,4)]){
        for(const d of [-2n,-1n,0n,1n,2n])if(z+d>0n)candidates.add((z+d)*g);
      }
      for(const other of ws)if(other.R*g%other.g===0n)candidates.add(other.R*g/other.g);
      const marks=[x1,x2,R];
      for(const x of candidates){
        if(marks.includes(x))continue;
        diag++;
        if(isProductSquare(a,b,c,x))marks.push(x);
      }
      if(marks.length>=4){
        const sig=[a,b,c].join(",");
        const old=found.get(sig)||{abc:[a,b,c].map(String),marks:[],parameters:[]};
        for(const x of marks.map(String))if(!old.marks.includes(x))old.marks.push(x);
        old.parameters.push([S,K,ij]);found.set(sig,old);
      }
    }
  }
  return {lo,N,radius,parameters,triples,regularThree:regs,nonbaseline,diag,rich:[...found.values()]};
}
function nGcd(a,b){while(b)[a,b]=[b,a%b];return a}
function sectors(N,qCap,kCap){
  const fields=[];
  let admissible=0,normChecks=0,seedTests=0;
  for(let h=2;h<=N;h++)for(let q=1;q<=qCap;q++){
    if((h*h-1)%q)continue;
    const T=(h*h-1)/q,W=2*h+q;
    const div=nGcd(T,W);
    for(let k=1;k<=Math.min(div,kCap);k++)if(div%k===0){
      const a=T/k,b=a+W/k,r=a*k+h,u=k*q,v=(W*W-4)*k/q;
      if(!Number.isSafeInteger(v)||!Number.isSafeInteger(a*k)||T*q!==h*h-1||W!==2*h+q)throw Error('integer range');
      const cap=Math.max(0,Math.floor((r*u-k*(W-2))/(u*k*(W-2))));
      admissible++;
      let seeds=[];
      for(let j=2;j*j<=1+u*cap;j++){
        if((j*j-1)%u)continue;
        const c=(j*j-1)/u,n=1+c*v;normChecks++;
        if(!Number.isSafeInteger(n))throw Error('square range');
        const root=Math.floor(Math.sqrt(n));
        if(root*root===n)seeds.push(c);
      }
      seedTests+=cap;
      if(seeds.length)fields.push({h,q,k,a,b,r,u,v,cap,seeds});
    }
  }
  return {N,qCap,kCap,admissible,normChecks,seedTests,fields};
}
function qrTables(cap){
  const primes=[17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151];
  const blocks=Math.ceil(cap/32);
  const rows=primes.map(p=>{
    const qr=new Uint8Array(p);for(let n=0;n<p;n++)qr[n*n%p]=1;
    return Array.from({length:p},(_,a)=>{
      const neg=new Int32Array(blocks),zero=new Int32Array(blocks);
      let v=1;
      for(let x=0;x<blocks*32;x++){
        v+=a;if(v>=p)v-=p;const m=1<<(x%32);
        if(v===0)zero[x>>5]|=m;else if(!qr[v])neg[x>>5]|=m;
      }
      return {neg,zero};
    });
  });
  return {cap,blocks,primes,rows};
}
function coefficientData(a,tables){
  return {a,rows:tables.primes.map((p,i)=>tables.rows[i][Number(a%BigInt(p))])};
}
function mixedCoefficients(row,seeds,rad){
  const {u,v,a,b,W,k}=row,out=new Set();
  for(const seed of seeds.map(BigInt)){
    const p0=isqrt(1n+u*seed),q0=isqrt(1n+v*seed);
    if(p0*p0!==1n+u*seed||q0*q0!==1n+v*seed)throw Error('bad seed');
    if(seed)out.add(seed);
    for(const sign of [-1n,1n]){
      let p=p0,q=q0;
      for(let j=1;j<=rad;j++){
        const P=W*p+sign*(u/k)*q,Q=W*q+sign*(v/k)*p;
        if(P%2n||Q%2n)throw Error('integrality');
        p=P/2n;q=Q/2n;
        const c=(p*p-1n)/u;
        if(1n+u*c!==p*p||1n+v*c!==q*q||c<=0n)throw Error('bad coefficient');
        out.add(c);
      }
    }
  }
  return [...out].sort((a,b)=>a<b?-1:a>b?1:0);
}
function mixedSearch(fields,tables,rad=3){
  const {cap,blocks,primes}=tables,rich=new Map();
  let triples=0,integerChecks=0,rationalCharts=0,forcedRegular=0,three=0,diag=0;
  for(const field of fields){
    const row=weighted(...[field.a,field.b,field.k,field.r].map(BigInt));
    const coeff=mixedCoefficients(row,[0,...field.seeds],rad),cache=new Map();
    const data=a=>{if(!cache.has(a))cache.set(a,coefficientData(a,tables));return cache.get(a)};
    for(let i=0;i<coeff.length;i++)for(let j=i+1;j<coeff.length;j++)for(let m=j+1;m<coeff.length;m++){
      const g=gcd(gcd(coeff[i],coeff[j]),coeff[m]),a=coeff[i]/g,b=coeff[j]/g,c=coeff[m]/g;
      const A=data(a).rows,B=data(b).rows,C=data(c).rows;
      const marks=new Set([row.u*g,row.v*g]);triples++;
      if(g>1n)rationalCharts++;
      const rn=c-a-b,rd=a*b;
      if(rn>0n&&rn%rd===0n){marks.add(rn/rd);forcedRegular++;}
      for(let block=0;block<blocks;block++){
        let mask=-1;
        for(let p=0;mask&&p<primes.length;p++){
          const e=A[p],f=B[p],h=C[p];
          mask&=~(e.neg[block]^f.neg[block]^h.neg[block])|e.zero[block]|f.zero[block]|h.zero[block];
        }
        while(mask){
          const bit=mask & -mask;mask^=bit;
          const xnum=1+block*32+31-Math.clz32(bit);
          if(xnum>cap)continue;
          const x=BigInt(xnum);
          if(marks.has(x))continue;
          integerChecks++;
          if(square((1n+a*x)*(1n+b*x)*(1n+c*x)))marks.add(x);
        }
      }
      if(marks.size>=3){
        three++;
        const candidates=new Set();
        for(const z of [row.W,row.r,row.a,row.b,row.u,row.v,...coeff,BigInt(field.h)**2n,BigInt(field.h)]){
          for(const d of [-1n,0n,1n])if(z+d>0n){
            candidates.add((z+d)*g);if((z+d)%g===0n)candidates.add((z+d)/g);
          }
        }
        for(const x of candidates){
          if(marks.has(x)||x<=BigInt(cap))continue;
          diag++;
          if(square((1n+a*x)*(1n+b*x)*(1n+c*x)))marks.add(x);
        }
      }
      if(marks.size>=4){
        const key=[a,b,c].join(','),entry=rich.get(key)||{abc:[a,b,c].map(String),marks:[],sources:[]};
        for(const x of marks)if(!entry.marks.includes(String(x)))entry.marks.push(String(x));
        entry.sources.push([field.h,field.q,field.k,i,j,m]);rich.set(key,entry);
      }
    }
  }
  return {fields:fields.length,rad,cap,triples,integerChecks,rationalCharts,forcedRegular,three,diag,rich:[...rich.values()]};
}
const single=search(30000);
const signed={}; for(const k of ['parameters','triples','regularThree','nonbaseline','diag'])signed[k]=single[k];
signed.rich=single.rich;
const candidate=sectors(12000,48,32);
const interval=mixedSearch(candidate.fields,qrTables(8192),3);
const digest={};
for(const k of ['fields','triples','rationalCharts','forcedRegular','integerChecks','three','diag','rich'])digest[k]=interval[k];
const counts={};for(const k of ['N','qCap','kCap','admissible','normChecks','seedTests'])counts[k]=candidate[k];
const answer={signed,weightedCandidates:counts,weighted:digest};
console.log(JSON.stringify(answer,null,2));
