// Directly check all divisor-cover counts, primitive Möbius inversion and all conjugate orbit inputs.
function gcd(a,b) {while(b) [a,b]=[b,a%b];return a;}
function mu(n) {
  let s=1;
  for(let p=2;p*p<=n;++p) if(n%p===0) {
    n/=p;if(n%p===0)return 0;s=-s;
  }
  return n===1?s:-s;
}
function ensure(test){if(!test)throw Error("finite-field check failed");}
function run(m,poly,t) {
  const Q=2**m,M=Q+1,N=Q*Q-1;
  const ex=new Int32Array(2*N),lg=new Int32Array(N+1);
  lg.fill(-1);
  let e=1;
  for(let i=0;i<N;++i) {
    ensure(lg[e]===-1);lg[e]=i;ex[i]=ex[i+N]=e;
    e<<=1;if(e&(N+1))e^=poly;
  }
  ensure(e===1 && gcd(t,N)===1 && t%2===1);
  const pow=(x,s)=>x?ex[(lg[x]*s)%N]:0;
  const hh=[0];
  for(let i=1;i<M;++i)hh.push(ex[(Q-1)*i]^ex[(Q-1)*(M-i)]);
  const divisors=[];for(let i=1;i<=M;++i)if(M%i===0)divisors.push(i);
  let mobius=0,coverChecks=0,primitive=0,sample=null;
  for(const b of divisors) {
    const histogram=new Map();
    for(let j=b;j<M;j+=b)histogram.set(hh[j],(histogram.get(hh[j])||0)+1);
    for(const a of divisors) {
      let n=0;
      for(let i=a;i<M;i+=a)n+=histogram.get(pow(hh[i],N-t))||0;
      const degree=a*b,genus=1+degree*(t+1)-a-b;
      ensure(BigInt(degree*n-M)**2n<=4n*BigInt(genus)**2n*BigInt(Q));++coverChecks;
      mobius+=mu(a)*mu(b)*n;
    }
  }
  for(let i=1;i<M;++i)if(gcd(i,M)===1) {
    const target=pow(hh[i],N-t);
    for(let j=1;j<M;++j)if(gcd(j,M)===1 && hh[j]===target) {
      ++primitive;
      if(sample!==null)continue;
      let r=1;while((r*i)%M!==j)++r;
      let d=Q-1-t;
      if(d<0)continue;
      while(d%M!==r)d+=Q-1;
      const x=pow(1^ex[(Q-1)*i],N-1),xs=new Set([0,1,ex[N/3],ex[2*N/3]]);
      let w=x;
      for(let k=0;k<2*m;++k) {
        for(const z of [w,pow(w,N-1),pow(w^1,N-1)]){xs.add(z);xs.add(z^1);}
        w=pow(w,2);
      }
      ensure(xs.size===6*m+4);
      for(const z of xs)ensure((pow(z,d)^pow(z^1,d))===1);
      sample={r,d,x,orbitInputs:xs.size};
    }
  }
  ensure(mobius===primitive);
  return {m,t,coverChecks,primitive,sample};
}
for(const [m,poly] of [[2,0x13],[3,0x43],[4,0x11d],[5,0x409],[6,0x1053],[7,0x4443],[8,0x1100b],[9,0x40081]]) {
  for(const t of [1,5,7,11])if(t<2**m-1 && gcd(t,2**(2*m)-1)===1)console.log(JSON.stringify(run(m,poly,t)));
}
