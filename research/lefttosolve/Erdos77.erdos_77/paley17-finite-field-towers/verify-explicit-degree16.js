'use strict';

// Coefficients are signed integer triples encoding (a + b*t)/d.
// The field operations use exact rational arithmetic and monic polynomial reduction.
const certificate = require('./explicit-degree16-coefficients.json');

function verifyTable(certificate) {
  const abs = x => x < 0n ? -x : x;
  function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
  function normFraction(n,d){if(!d)throw Error('zero denominator');if(!n)return [0n,1n];const g=gcd(n,d)*(d<0n?-1n:1n);return [n/g,d/g];}
  const base={zero:[0n,1n],one:[1n,1n], from:x=>[BigInt(x),1n],isZero:x=>x[0]===0n,
    add:(a,b)=>{if(!a[0])return b;if(!b[0])return a;return normFraction(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);},
    neg:a=>[-a[0],a[1]],mul:(a,b)=>{if(!a[0]||!b[0])return [0n,1n];return normFraction(a[0]*b[0],a[1]*b[1]);}};
  function extension(F,poly){
    const n=poly.length,zero=()=>Array(n).fill(F.zero),of=a=>{const v=zero();v[0]=a;return v;};
    return {zero:zero(),one:of(F.one),from:x=>of(F.from(x)),of,
      isZero:a=>a.every(F.isZero),add:(a,b)=>a.map((x,i)=>F.add(x,b[i])),neg:a=>a.map(F.neg),
      mul:(a,b)=>{const v=Array(2*n-1).fill(F.zero);
        for(let i=0;i<n;i++)if(!F.isZero(a[i]))for(let j=0;j<n;j++)if(!F.isZero(b[j]))v[i+j]=F.add(v[i+j],F.mul(a[i],b[j]));
        for(let i=2*n-2;i>=n;i--)if(!F.isZero(v[i]))for(let j=0;j<n;j++)if(!F.isZero(poly[j]))v[i-n+j]=F.add(v[i-n+j],F.neg(F.mul(v[i],poly[j])));return v.slice(0,n);}};
  }
  const T=extension(base,[base.from(17),base.zero]);
  const tval=tr=>[normFraction(BigInt(tr[0]),BigInt(tr[2])),normFraction(BigInt(tr[1]),BigInt(tr[2]))];
  const delta=tval(certificate.w2[0]);
  const W=extension(T,[T.neg(delta),T.zero]);const wval=z=>z.map(tval);
  const monic=Array.from({length:4},(_,i)=>wval(certificate['poly'+i]));
  const E=extension(W,monic),z=[W.zero,W.one,W.zero,W.zero],co=n=>E.of(wval(certificate[n]));
  const evaluate=(pref,a)=>[0,1,2,3].reduceRight((s,i)=>E.add(E.mul(s,a),co(pref+i)),E.zero);
  const xs=[z];for(let j=1;j<4;j++)xs.push(evaluate('shift',xs.at(-1)));
  const closes=E.isZero(E.add(evaluate('shift',xs[3]),E.neg(z)));if(!closes)throw Error('Galois 4-cycle');
  for(let i=0;i<4;i++) {
    let val=E.one;for(let j=3;j>=0;j--)val=E.add(E.mul(val,xs[i]),E.of(monic[j]));
    if(!E.isZero(val))throw Error('conjugate outside minimal quartic');
    for(let j=0;j<i;j++)if(E.isZero(E.add(xs[i],E.neg(xs[j]))))throw Error('short quartic orbit');
  }
  const ys=xs.map(x=>evaluate('cross',x)),coordinates=new Map([[0,co('origin')]]);
  [1,2,4,8].forEach((s,j)=>coordinates.set(s,xs[j]));[3,6,5,7].forEach((s,j)=>coordinates.set(s,ys[j]));
  const qr=new Set([1,2,4,8,9,13,15,16]),edge=(i,j)=>Number(qr.has((i-j+17)%17)),sites=[2,4,5,3,7,8,1,6,0];
  function det(A) {
    const n=A.length, dp=Array(1<<n).fill(E.zero);dp[0]=E.one;
    for(let mask=0;mask<(1<<n)-1;mask++){if(E.isZero(dp[mask]))continue;const r=mask.toString(2).replace(/0/g,'').length;
      for(let j=0;j<n;j++)if(!(mask&(1<<j))&&!E.isZero(A[r][j])){
        let v=E.mul(dp[mask],A[r][j]);if(((mask>>(j+1)).toString(2).replace(/0/g,'').length)%2)v=E.neg(v);
        const next=mask|(1<<j);dp[next]=E.add(dp[next],v);}}
    return dp.at(-1);
  }
  const out=[];
  for(const sign of [1,-1]) {
    const I=sign===1?sites:sites.slice(0,8),A=I.map(i=>I.map(j=>E.add(i===j?coordinates.get(i):E.zero,E.from(i===0?2*edge(0,j):j===0?edge(i,0):edge(i,j)+sign*edge(i,-j)))));
    const use=[0,1,2,3,4,5], sub=(r,c)=>r.map(i=>c.map(j=>A[i][j]));
    const pivot=det(sub(use,use));if(E.isZero(pivot))throw Error('zero pivot '+sign);let cnt=0;
    for(let i=6;i<I.length;i++)for(let j=6;j<I.length;j++){
      if(!E.isZero(det(sub([...use,i],[...use,j]))))throw Error('nonvanishing bordered determinant '+[sign,i,j]);cnt++;}
    out.push({sector:sign===1?'even':'odd',dimension:I.length,pivot_nonzero:true,zero_bordered_determinants:cnt});
  }
  return {cyclic_coordinate_map:closes,symmetry_sectors:out,cyclic_quartic_roots:4,degree:16};
}

function primeChecks(C,limit=2000) {
 const primes=[];for(let p=3;p<=limit;p+=2){if(!primes.some(q=>q*q<=p&&p%q===0))primes.push(p);}
 let deltaNonsquare=null,irreducible=null,inertPlaces=[];
 for(const p of primes) {
  const B=BigInt(p),mod=x=>(x%p+p)%p,coef=x=>Number((BigInt(x)%B+B)%B);
  const den=Object.values(C).flat().map(v=>coef(v[2]));if(p===17||den.includes(0))continue;
  const pow=(x,n)=>{let a=1;for(;n;n=Math.floor(n/2)){if(n%2)a=mod(a*x);x=mod(x*x);}return a;};
  const inv=x=>{if(!x)throw Error('modular zero denominator');return pow(x,p-2);};
  const scalar=(t,tr)=>mod((coef(tr[0])+t*coef(tr[1]))*inv(coef(tr[2])));
  const roots=new Map();for(let i=0;i<p;i++){let q=mod(i*i);if(!roots.has(q))roots.set(q,[]);roots.get(q).push(i);}
  const ts=roots.get(mod(-17))||[];
  for(const t of ts){const delta=scalar(t,C.w2[0]),ws=roots.get(delta)||[];if(!ws.length&&!deltaNonsquare)deltaNonsquare={p,t,delta};
   for(const w of ws){if(!w)continue;const scalarW=n=>mod(scalar(t,C[n][0])+w*scalar(t,C[n][1])),f=Array.from({length:4},(_,i)=>scalarW('poly'+i));f.push(1);
    const ev=(v,x)=>v.reduceRight((a,b)=>mod(a*x+b),0), deriv=f.slice(1).map((v,i)=>mod((i+1)*v));
    const zroots=[];for(let z=0;z<p;z++)if(!ev(f,z)&&ev(deriv,z))zroots.push(z);
    if(zroots.length && !roots.has(mod(17))&&!inertPlaces.some(v=>v.p===p)){
      const z=zroots[0],ef=(n,x)=>[0,1,2,3].reduceRight((a,i)=>mod(a*x+scalarW(n+i)),0);
      const x=[z];for(let j=1;j<4;j++)x.push(ef('shift',x.at(-1)));
      const y=x.map(z=>ef('cross',z)),sites=[1,2,4,8,3,6,5,7,0],ds=[...x,...y,scalarW('origin')];
      const diagonal=Array.from({length:17},(_,i)=>ds[sites.indexOf(Math.min(i,17-i))]);
      const qr=new Set([1,2,4,8,9,13,15,16]),A=diagonal.map((v,i)=>diagonal.map((_,j)=>j===i?v:Number(qr.has((j-i+17)%17))));
      let rank=0;for(let j=0;j<17&&rank<17;j++){let k=rank;while(k<17&&!A[k][j])k++;if(k===17)continue;
        [A[rank],A[k]]=[A[k],A[rank]];const scale=inv(A[rank][j]);for(let i=rank+1;i<17;i++){const v=mod(A[i][j]*scale);for(let l=j;l<17;l++)A[i][l]=mod(A[i][l]-v*A[rank][l]);}rank++;}
      if(rank!==12)throw Error('unexpected specialized rank '+rank);
      inertPlaces.push({p,t,w,z,quartic:f,derivative:ev(deriv,z),rank,diagonal});
    }
    if(!irreducible&&!zroots.length){const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
     const rem=(u,v)=>{let a=u.slice();while(a.length>=v.length){const k=a.length-v.length,z=mod(a.at(-1)*inv(v.at(-1)));for(let i=0;i<v.length;i++)a[i+k]=mod(a[i+k]-z*v[i]);trim(a);}return a;};
     const mult=(u,v)=>{let a=new Array(7).fill(0);u.forEach((x,i)=>v.forEach((y,j)=>a[i+j]=mod(a[i+j]+x*y)));return rem(trim(a),f);};
     const fpow=u=>{let n=p,a=[1];while(n){if(n%2)a=mult(a,u);u=mult(u,u);n=Math.floor(n/2);}return a;};
     let h=[0,1],mid;for(let i=1;i<=4;i++){h=fpow(h);if(i===2)mid=h.slice();}
     mid[1]=mod((mid[1]||0)-1);mid[0]??=0;let a=f,b=trim(mid);while(b.length)[a,b]=[b,rem(a,b)];
     if(h.join()=== '0,1' && a.length===1)irreducible={p,t,w,quartic:f,frobenius_fourth:h,gcd_degree:0};
    }
   }
  }
 }
 return {delta_nonsquare:deltaNonsquare,quartic_irreducible:irreducible,nonsplit_degree_one_places:inertPlaces,prime_bound:limit};
}

const result = {number_field:verifyTable(certificate), reductions:primeChecks(certificate,2000)};
if (result.reductions.delta_nonsquare?.p !== 13 || result.reductions.quartic_irreducible?.p !== 7 || result.reductions.nonsplit_degree_one_places[0]?.p !== 139) throw Error('Unexpected defining-field certificate');
console.log(JSON.stringify(result,null,2));
