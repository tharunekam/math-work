"use strict";

// Verify the code, valuation and systematic-Fourier estimates with integer arithmetic.
function check(x,msg){if(!x) throw Error(msg);}
function digits(x,mod,n) {
  const a=[];
  for(let i=0;i<n;i++){a.push(x%mod);x=Math.floor(x/mod);}
  return a;
}
function columns(q,l) {
  return Array.from({length:q**(l-1)},(_,i)=>[1,...digits(i,q,l-1)]);
}
function dot(a,b) {return a.reduce((s,x,i)=>s+x*b[i],0);}
function valuationTest(l) {
  const q=3,M=9,C=columns(q,l),n=C.length;
  let worst=0,attained=0,divisible=0;
  for(let z=1;z<M**l;z++) {
    const a=digits(z,M,l),div=a.every(x=>x%q===0)?q:1;
    if(div>1) divisible++;
    const red=a.map(x=>(x/div)%q);
    let zero=0;
    for(const c of C) {
      const source=dot(red,c)%q;
      const target=dot(a,c)%M;
      if(target===0)zero++;
      check(source===0 || target!==0,"nonzero symbol survives lifting");
    }
    check(zero<=n/q,"distance of full affine evaluation code");
    worst=Math.max(worst,zero);
    if(zero===n/q)attained++;
  }
  return {dimension:l,columns:n,nonzeroFrequencies:M**l-1,divisible,worstZeros:worst,attained};
}
function hadamard(values) {
  const a=values.slice();
  for(let s=1;s<a.length;s*=2) for(let k=0;k<a.length;k+=2*s)
    for(let i=k;i<k+s;i++){const u=a[i],v=a[i+s];a[i]=u+v;a[i+s]=u-v;}
  return a;
}
function thirdRootFlats() {
  const C=columns(3,3),n=C.length,N=1<<n;
  const totals=[0,0,0];let equality=0;
  for(let f=1;f<27;f++) {
    const u=digits(f,3,3),a=C.map(c=>dot(c,u)%3),active=a.filter(c=>c!==0).length;
    const phases=[0];
    for(let x=1;x<N;x++){const j=31-Math.clz32(x&-x);phases[x]=(phases[x^(1<<j)]+a[j])%3;}
    const W=[0,1,2].map(z=>hadamard(phases.map(x=>Number(x===z))));
    function test(d,fourier) {
      const mass=N>>d;
      const [p,q,r]=fourier;
      check(p+q+r===N && [p,q,r].every(x=>x>=0 && x%(1<<d)===0),"affine residue counts");
      const sum=(2*p-q-r)**2+3*(q-r)**2;
      const exp=Math.max(0,active-2*d);
      // The displayed counts are scaled by 2^d, so the total is N.
      check(sum*4**exp<=4*N**2*3**exp,"systematic bound for a third root");
      if(sum*4**exp===4*N**2*3**exp)equality++;
      check(mass*(1<<d)===N,"flat size");totals[d]++;
    }
    test(0,W.map(v=>v[0]));
    for(let s=1;s<N;s++) for(const sign of [-1,1])test(1,W.map(v=>v[0]+sign*v[s]));
    for(let s=1;s<N;s++) for(let t=s+1;t<N;t++) if(t<(s^t))
      for(const b of [-1,1]) for(const c of [-1,1])
        test(2,W.map(v=>v[0]+b*v[s]+c*v[t]+b*c*v[s^t]));
  }
  return {hostDimension:n,nonzeroFrequencies:26,flatFrequencyTests:totals,equality};
}
function obstruction() {
  let vertices=0;
  for(let n=12;n<=19;n++) {
    const M=5,w=2,res=M+1+((n-M-1)%2),pairs=(n-res)/2;
    let s=0;
    while((pairs+s)%M!==w-1)s++;
    check(s<M,"adjust weight to boundary");
    for(let a=0;a<2**pairs;a++) {
      let x=0;
      for(let j=1;j<=s;j++)x|=1<<j;
      for(let j=0;j<pairs;j++)x|=1<<(res+2*j+((a>>j)&1));
      let weight=0;for(let y=x;y;y&=y-1)weight++;
      check(!(x&1) && Math.floor((weight%M)/w)!==Math.floor(((weight+1)%M)/w),
        "every marked edge in the flat crosses");
      vertices++;
    }
  }
  return {modulus:5,width:2,dimensions:[12,19],crossingVertices:vertices};
}
console.log(JSON.stringify({valuation:[valuationTest(3),valuationTest(4)],
  thirdRoot:thirdRootFlats(),halfRankObstruction:obstruction()},null,2));
