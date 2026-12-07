function verifyMultiplicity() {
  const D=x=>10n**BigInt(String(x).length);
  const starts=[2,3,5,7,11,13,17,23,53,97,101,109,127,131,137,257,997,1009];
  const boundary=[1,2,3,4,5,8,9,10,11,16,37,98,99,100,101,128];
  let seed=7901347;
  function next(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%m;}
  let cases=0,maxDigits=0,highPrimeExamples=0;
  for(let i=0;i<30000;i++){
    const k=1+next(9),indices=Array.from({length:starts.length},(_,j)=>j);
    for(let h=0;h<k;h++){const j=h+next(indices.length-h);[indices[h],indices[j]]=[indices[j],indices[h]];}
    const ps=indices.slice(0,k).sort((x,y)=>x-y).map(j=>starts[j]);
    const exps=ps.map(()=>boundary[next(boundary.length)]);
    let N=1n,code=0n,excess=0;
    for(let j=0;j<k;j++){
      const p=BigInt(ps[j]),e=exps[j];
      code=(code*D(p)+p)*D(e)+BigInt(e);
      N*=p**BigInt(e);excess+=e-1;
      for(const [cut,r] of [[3,2],[13,10],[131,100]])if(p>=cut){
        if(D(e)*BigInt(r)**BigInt(e-1)>10n*p**BigInt(e-1))throw Error("width charge");
        if(cut===131)highPrimeExamples++;
      }
    }
    if(2n*2n**BigInt(excess)*(code+1n)>3n*D(exps[0])*100n**BigInt(k-1)*N)throw Error("prefix budget");
    maxDigits=Math.max(maxDigits,String(N).length);cases++;
  }
  for(let k=1;k<=1500;k++){
    const loss=D(8*k-1)/10n,B=15n*100n**BigInt(k-1);
    if(B*loss>2n**BigInt(7*k))throw Error("global threshold");
  }
  return {factorizations:cases,maximum_product_digits:maxDigits,charges_at_primes_at_least_131:highPrimeExamples,thresholds_replayed:1500};
}
console.log(JSON.stringify(verifyMultiplicity(),null,2));
