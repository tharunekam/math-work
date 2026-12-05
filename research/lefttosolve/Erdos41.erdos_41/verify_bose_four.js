"use strict";

// Independent exact-integer verifier. Coefficients are stored in ascending degree.
function verifyFourPoint(cert) {
  function check(ok,message) { if (!ok) throw new Error(message); }
  function power(x,k,one,mul) {
    let acc=one;
    while (k>0n) {
      if (k%2n) acc=mul(acc,x);
      x=mul(x,x); k/=2n;
    }
    return acc;
  }
  const ints={zero:0n,one:1n,isZero:x=>x===0n,add:(a,b)=>a+b,
              neg:a=>-a,mul:(a,b)=>a*b};
  function polys(K) {
    function trim(xs) {
      let n=xs.length;
      while(n && K.isZero(xs[n-1])) n--;
      return xs.slice(0,n);
    }
    function add(a,b) {
      return trim(Array.from({length:Math.max(a.length,b.length)},
        (_,i)=>K.add(a[i]??K.zero,b[i]??K.zero)));
    }
    function neg(a) {return a.map(K.neg);}
    function mul(a,b) {
      if(!a.length || !b.length) return [];
      const r=Array(a.length+b.length-1).fill(K.zero);
      for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)
        r[i+j]=K.add(r[i+j],K.mul(a[i],b[j]));
      return trim(r);
    }
    function divide(a,b) {
      check(b.length>0,"division by zero polynomial");
      const lead=b.at(-1);
      const inverse=K.isZero(K.add(lead,K.neg(K.one)))?K.one:K.inv(lead);
      const quot=Array(Math.max(0,a.length-b.length+1)).fill(K.zero);
      let rem=a.slice();
      while(rem.length>=b.length) {
        const shift=rem.length-b.length;
        const c=K.mul(rem.at(-1),inverse);
        quot[shift]=c;
        for(let j=0;j<b.length;j++)
          rem[j+shift]=K.add(rem[j+shift],K.neg(K.mul(c,b[j])));
        rem=trim(rem);
      }
      return [trim(quot),rem];
    }
    function monic(a) {return mul(a,[K.inv(a.at(-1))]);}
    function gcd(a,b) {
      while(b.length) [a,b]=[b,divide(a,b)[1]];
      return monic(a);
    }
    return {zero:[],one:[K.one],isZero:a=>a.length===0,add,neg,mul,trim,divide,gcd};
  }
  function quotient(K,f) {
    const R=polys(K);
    const reduce=a=>R.divide(a,f)[1];
    return {...R,mul:(a,b)=>reduce(R.mul(a,b)),reduce};
  }
  const P=polys(ints),plus=P.add,times=P.mul,minus=(a,b)=>plus(a,P.neg(b));
  const D=[1n,1n,1n,1n],c0=[0n,0n,0n,1n],c1=[0n,0n,1n,1n],c2=[0n,1n,1n,1n];
  const seen={};let vec=[[1n],[],[]],den=[1n];
  for(let i=1;i<=23;i++) {
    const [a,b,c]=vec;
    vec=[P.neg(times(c0,c)),minus(times(D,a),times(c1,c)),minus(times(D,b),times(c2,c))];
    den=times(den,D);
    if(i===4||i===23) seen[i]=[minus(vec[0],den),vec[1],vec[2]];
  }
  const F=[];
  for(const [i,j] of [[0,1],[0,2],[1,2]]) {
    let v=minus(times(seen[4][i],seen[23][j]),times(seen[4][j],seen[23][i]));
    check(v.length>0,"zero raw minor");
    for(const f of [[0n,1n],[1n,1n],[1n,0n,1n]]) {
      for(;;) {const [q,r]=P.divide(v,f);if(r.length) break;v=q;}
    }
    F.push(v);
  }
  const [left,right]=cert.bezout.map(c=>c.map(BigInt));
  const H=BigInt(cert.resultant_multiple);
  const bez=plus(times(left,F[0]),times(right,F[2]));
  check(bez.length===1 && bez[0]===H,"integer polynomial Bezout identity");

  const established=new Set(["2"]);
  function prime(p) {
    if(established.has(String(p)))return;
    const v=cert.primes[String(p)];check(v && p>2n,"missing prime certificate");
    const w=BigInt(v.witness),factors=v.factors.map(([q,e])=>[BigInt(q),e]);
    let total=1n;
    const prod=(x,y)=>x*y%p;
    check(power(w,p-1n,1n,prod)===1n,"bad order");
    for(const [q,e] of factors) {
      check(q>=2n && q<p && Number.isInteger(e) && e>=1,"factorization");
      prime(q); total*=q**BigInt(e);
      check(power(w,(p-1n)/q,1n,prod)!==1n,"insufficient root order");
    }
    check(total===p-1n,"incomplete factorization");
    established.add(String(p));
  }
  let product=1n;const outcomes=[];
  for(const v of cert.residue_cases) {
    const p=BigInt(v.p);prime(p);product*=p;
    const red=x=>(x%p+p)%p;
    const K={...ints,add:(a,b)=>red(a+b),neg:a=>red(-a),mul:(a,b)=>red(a*b)};
    K.inv=a=>power(a,p-2n,1n,K.mul);
    const R=polys(K),factors=v.factors.map(f=>f.map(BigInt));
    const reduced=F.map(f=>R.trim(f.map(red)));
    const g=reduced.reduce(R.gcd);
    const factprod=factors.reduce(R.mul,R.one);
    check(R.isZero(R.add(g,R.neg(factprod))),"incorrect factorization of common minors");
    for(const f of factors) {
      const d=f.length-1;check(d===1||d===2,"expected factor degree");
      check(f.at(-1)===1n,"factor is not monic");
      if(d===2)check(power(red(f[1]*f[1]-4n*f[0]),(p-1n)/2n,1n,K.mul)===p-1n,"reducible quadratic parameter");
      const E=quotient(K,f),s=E.reduce([0n,1n]),q=p**BigInt(d);
      const s2=E.mul(s,s),s3=E.mul(s,s2),de=E.add(E.one,E.add(s,E.add(s2,s3)));
      check(!E.isZero(de),"singular parameter denominator");
      const inv=power(de,q-2n,E.one,E.mul);
      const m=[E.mul(inv,s3),E.mul(inv,E.mul(s2,E.add(s,E.one))),
               E.mul(inv,E.mul(s,E.add(E.one,E.add(s,s2)))),E.one];
      const L=quotient(E,m),t=[E.zero,E.one];
      const eq=(a,b)=>L.isZero(L.add(a,L.neg(b)));
      const splitsOverBase=eq(power(t,q,L.one,L.mul),t);
      const dividesCubicFrob=eq(power(t,q**3n,L.one,L.mul),t);
      check(splitsOverBase||!dividesCubicFrob,"surviving irreducible cubic");
      outcomes.push({p:String(p),degree:d,factor:f.map(String),q:String(q),
                     t_q_eq_t:splitsOverBase,t_q3_eq_t:dividesCubicFrob});
    }
  }
  check(product===H,"characteristic list does not cover Bezout multiple");
  return {exponents:cert.exponents,minor_degrees:F.map(x=>x.length-1),
          bezout_multiple:String(H),prime_certificates:established.size-1,outcomes};
}

if(typeof require!=="undefined" && require.main===module) {
  const cert=JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"));
  console.log(JSON.stringify(verifyFourPoint(cert),null,2));
}
