const replay = function(){
  let configurations=0,pairs=0,normChecks=0,thresholdChecks=0,primeCertificates=0,certifiedTwo=0,productCertificates=0,binaryOverlap=0,maxProduct=1,failures=0;
  const primes=[2,3,5,11,17,23,29,41,47,53,59];
  function val(n,p){let k=0;if(n===0)return Infinity;while(n%p===0){n/=p;k++}return k}
  const assert=(c,m)=>{if(!c)throw Error(m)};
  function check(S){
    const n=S.length,c=new Map(),es=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      let a=S[i][0]-S[j][0],b=S[i][1]-S[j][1],q=a*a-a*b+b*b;
      c.set(q,(c.get(q)||0)+1);es.push([a,b,q]);pairs++;
    }
    let D=Math.max(...c.keys()),R=[...c.values()].filter(v=>v<=n).length;
    assert(c.get(D)<=n,"diameter not rare");
    let witness=false,product=1;
    for(const p of primes){
      let max=0;
      for(const [a,b,q] of es){
        const k=p===3?Math.min(2*val(a+b,3),2*val(b,3)+1):Math.min(val(a,p),val(b,p));
        const v=val(q,p);
        assert(v===(p===3?k:2*k),"norm valuation");
        normChecks++;max=Math.max(max,v);
      }
      let deepest=0;
      for(const q of c.keys())if(val(q,p)===max)deepest=Math.max(deepest,q);
      assert(c.get(deepest)<=n,"terminal max not rare");
      if(val(D,p)<max){witness=true;primeCertificates++}
      let h=0,q=p===3?p:p*p;
      while(q**(h+1)<n)h++;
      const required=p===3?h:2*h;
      assert(max>=required,"pigeonhole");
      thresholdChecks++;
      product*=p**required;
    }
    maxProduct=Math.max(maxProduct,product);
    if(D%product!==0){assert(witness,"product did not yield witness");productCertificates++}
    if(witness){assert(R>=2,"certificate");certifiedTwo++}
    configurations++;
  }
  const grid=[];for(let a=0;a<4;a++)for(let b=0;b<4;b++)grid.push([a,b]);
  for(let mask=0;mask<65536;mask++){const S=grid.filter((_,i)=>mask&(1<<i));if(S.length>=5)check(S)}
  let seed=0x9d7fe34a;const random=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
  for(let t=0;t<4000;t++){let n=5+random(20),S=new Map();while(S.size<n){let a=random(65)-32,b=random(65)-32;S.set(a+","+b,[a,b])}check([...S.values()])}
  return {ring:"Z[omega], omega^2+omega+1=0",primes,configurations,pairs,normChecks,thresholdChecks,primeCertificates,certifiedTwo,productCertificates,maxProduct,failures,scope:"Exact finite integer replay; not native Lean acceptance and not unrestricted coverage."};
};
console.log(JSON.stringify(replay(),null,2));
