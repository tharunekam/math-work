function checkNativeTrace() {
  const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
  const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
  const conj=a=>[a[0],-a[1]];
  let seed=381971, unit=()=>((seed=seed*48271%2147483647)%5)-2;
  const rows=[[0,1,4,13,32],[0,3,8,26,43,107,161],[0,6,14,23,47,68,120,252]];
  let probes=0, nativeTriples=0, cyclicChecks=0, moments=0;
  for(const A of rows) {
    const N=A.length, rep=new Map();
    const triple=new Set();
    for(let i=0;i<N;i++) for(let j=0;j<=i;j++) for(let k=0;k<=j;k++) {
      const t=A[i]+A[j]+A[k];
      if(triple.has(t))throw Error("row");
      triple.add(t);
    }
    for(let i=0;i<N;i++) for(let j=0;j<N;j++) if(i!==j) rep.set(A[i]-A[j],[i,j]);
    for(const [d,a] of rep) for(const [e,b] of rep) {
      const c=rep.get(-d-e); if(!c)continue;
      if(!((a[1]===b[0]&&b[1]===c[0]&&c[1]===a[0])||
           (a[1]===c[0]&&c[1]===b[0]&&b[1]===a[0])))throw Error("cycle");
      nativeTriples++;
    }
    for(let z=0;z<50;z++) {
      const co=new Map(); let mass=1;
      for(const d of rep.keys()) if(d>0) {
        const v=[unit(),unit()]; co.set(d,v);co.set(-d,conj(v));
        mass+=2*(Math.abs(v[0])+Math.abs(v[1]));
      }
      co.set(0,[mass,0]);
      let t=0,tr3=[0,0],m2=[0,0],m3=[0,0];
      for(const [d,a] of co) {
        m2=add(m2,mul(a,co.get(-d)));
        if(d)t+=a[0]*a[0]+a[1]*a[1];
        for(const [e,b] of co) if(co.has(-d-e))m3=add(m3,mul(mul(a,b),co.get(-d-e)));
      }
      for(let i=0;i<N;i++)for(let j=0;j<N;j++)for(let k=0;k<N;k++)if(i!==j&&j!==k&&k!==i)
        tr3=add(tr3,mul(mul(co.get(A[i]-A[j]),co.get(A[j]-A[k])),co.get(A[k]-A[i])));
      if(m2[0]!==mass*mass+t||m2[1]||tr3[1]||m3[1]||
         m3[0]!==mass**3+3*mass*t+2*tr3[0])throw Error("trace");
      if(m2[0]**2>mass*m3[0])throw Error("Holder");
      moments+=2;
      // Integer grid modulo 4*diameter+1 cannot alias a native triple through zero.
      const Q=4*(A[N-1]-A[0])+1;
      for(const d of co.keys()) for(const e of co.keys()) {
        let u=((-(d+e))%Q+Q)%Q; if(u>Q/2)u-=Q;
        if(co.has(u)&&u!==-d-e)throw Error("grid folding");
        cyclicChecks++;
      }
      probes++;
    }
  }
  return {hermitian_polynomials:probes,ordered_directed_native_zero_triples:nativeTriples,
          cubic_and_quadratic_histograms:moments,modular_alias_tests:cyclicChecks};
}

console.log(JSON.stringify(checkNativeTrace(),null,2));
