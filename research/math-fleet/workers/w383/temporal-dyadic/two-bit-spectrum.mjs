function twoBitAudit(maxK){
  const N=2**maxK, bits=new Int8Array(N);
  let row=1n;
  for(let t=0;t<N;t++){
    bits[t]=Number((row>>BigInt(t))&1n)?1:-1;
    row=(row<<2n)^((row<<1n)|row);
  }
  const audits=[];
  for(let k=5;k<=maxK;k++){
    const n=2**k, signs=Int32Array.from(bits.subarray(0,n));
    const corr=[];let total=0, sum=0, prefixMax=0, maxFlux=0, flux=0, e=0;
    for(let i=0;i<k;i++){const a=[];
      for(let j=i+1;j<k;j++){
        const mask=2**i+2**j;let c=0;
        for(let t=0;t<n;t++)c+=bits[t]*bits[t^mask];
        a.push(c);total+=c;
      }corr.push(a);
    }
    const weights=new Int8Array(n);
    for(let t=1;t<n;t++)weights[t]=weights[t>>1]+(t&1);
    for(let h=1;h<n;h*=2)for(let b=0;b<n;b+=2*h)for(let j=b;j<b+h;j++){
      const l=signs[j],r=signs[j+h];signs[j]=l+r;signs[j+h]=l-r;
    }
    let byLevel=Array(k+1).fill(0),parseval=0,walsh=0;
    for(let t=0;t<n;t++){
      const w=weights[t],power=signs[t]**2;
      byLevel[w]+=power;parseval+=power;walsh+=power*(k-2*w)**2;
      let adj=0;
      for(let j=0;j<k;j++)adj+=bits[t^(2**j)];
      e+=adj**2;sum+=bits[t];prefixMax=Math.max(prefixMax,Math.abs(sum));
      flux+=bits[t]*(k-bits[t]*adj)/2;maxFlux=Math.max(maxFlux,Math.abs(flux));
    }
    if(parseval!==n*n||walsh!==n*e||e!==k*n+2*total||flux!==0)throw Error('identity at '+k);
    if(!Number.isSafeInteger(walsh))throw Error('increase arithmetic width');
    audits.push({k,n,completeExcess:sum,prefixMax,maxFlux,degreeEnergy:e,
      twoBitCorrelationsUpperTriangle:corr,sumTwoBitCorrelations:total,
      squaredUnnormalizedWalshMassByLevel:byLevel,walshEnergyTimesN:walsh});
  }
  return audits;
}
console.log(JSON.stringify(twoBitAudit(18),null,2));
