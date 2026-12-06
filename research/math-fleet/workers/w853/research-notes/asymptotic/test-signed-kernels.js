"use strict";
function testSignedKernels() {
  const cases=[[4,[6,-4,3]],[4,[-1,7,-5]],[8,[2,-3,2,-1,1,-2,3]],[8,[-4,1,2,1,-2,2,1]]];
  function population(n) {let c=0;while(n){c++;n&=n-1}return c;}
  function permanentOracle(M) {
    const n=M.length,L=1<<n,cache=new Map([[0,1n]]);
    return function per(rows,cols) {
      const key=rows*L+cols;
      if(cache.has(key))return cache.get(key);
      const first=rows&-rows, i=Math.log2(first);
      let sum=0n;
      for(let z=cols;z;z&=z-1){let bit=z&-z;sum+=M[i][Math.log2(bit)]*per(rows^first,cols^bit);}
      cache.set(key,sum);
      return sum;
    };
  }
  const results=[];
  for(const [n,eigs] of cases){
    const L=1<<n,all=L-1;
    const char=(i,h)=>population(i&h)%2===0?1:-1;
    const kernel=abs=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>
      BigInt(eigs.reduce((s,e,k)=>s+(abs?Math.abs(e):e)*char(i,k+1)*char(j,k+1),0))));
    const B=kernel(false),absB=kernel(true),adjust=(M,z)=>M.map(row=>row.map(v=>16n+BigInt(z)*v));
    const perB=permanentOracle(B),pMinus=permanentOracle(adjust(B,-1)),pPlus=permanentOracle(adjust(absB,1));
    const scale=16*n, fac=[1n];for(let k=1;k<=n;k++)fac[k]=fac[k-1]*BigInt(k);
    let identities=0,boundCount=0,tight=0,indefiniteSigns=0,maxRatio=0;
    for(let r=1;r<=2;r++){
      const m=n-r, omitted=Array.from({length:L},(_,i)=>i).filter(i=>population(i)===r);
      for(const R of omitted)for(const C of omitted){
        let rows=all^R,cols=all^C,recon=0n;
        for(let A=rows;;A=(A-1)&rows) {
          const k=population(A);
          let sum=0n;
          for(let F=cols;;F=(F-1)&cols){
            if(population(F)===k)sum+=perB(A,F);
            if(F===0)break;
          }
          if(sum<0n)indefiniteSigns++;
          recon+=(k%2?-1n:1n)*fac[m-k]*16n**BigInt(m-k)*sum;
          if(A===0)break;
        }
        if(recon!==pMinus(rows,cols))throw Error("signed Wick coefficient test failed");
        identities++;
        if(R===C)continue;
        let diff=2n*pMinus(rows,cols)-pMinus(rows,rows)-pMinus(cols,cols);
        if(diff<0n)diff=-diff;
        let norm=pPlus(rows,rows)+pPlus(cols,cols)-2n*pPlus(rows,cols);
        if(diff>norm)throw Error("signed norm test failed");boundCount++;
        if(diff===norm)tight++;
        if(norm)maxRatio=Math.max(maxRatio,Number(diff)/Number(norm));
      }
    }
    results.push({n,eigenNumerators:eigs,eigenDenominator:16,matrixDenominator:scale,identities,boundCount,tight,indefiniteSigns,maxRatio});
  }
  return results;
}
console.log(JSON.stringify(testSignedKernels(),null,2));
