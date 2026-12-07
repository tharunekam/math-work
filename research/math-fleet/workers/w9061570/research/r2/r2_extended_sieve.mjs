function extendedPrimeSieve(low,high,indices){
  if(!Number.isSafeInteger(low)||!Number.isSafeInteger(high)||low<2||high<=low||high>1000000001)throw Error('invalid sieve shell');
  if(!indices.length||indices.some((x,i)=>!Number.isSafeInteger(x)||x<0||x>4095||i>0&&x<=indices[i-1]))throw Error('invalid indices');
  const M=65536, gaps=indices.slice(1).map((v,i)=>v-indices[i]), maxGap=Math.max(1,...gaps);
  // The two temporary products and their sum are below 2^48 throughout.
  const mul=(x,y,p)=>((x*(y%M))+((x*Math.floor(y/M))%p)*M)%p;
  const certificate=(p,t)=>{const m=83339n*BigInt(p);let e=12460+83338*t,ans=1n,base=10n;
    for(;e;e=Math.floor(e/2),base=base*base%m)if(e%2)ans=ans*base%m;
    return (35730n*ans+1n)%m===0n;};
  const bound=Math.floor(Math.sqrt(high-1)),baseMark=new Uint8Array(bound+1),pr=[];
  for(let p=2;p<=bound;p++)if(!baseMark[p]){pr.push(p);for(let j=p*p;j<=bound;j+=p)baseMark[j]=1;}
  const result={low,high,indices,primes_tested:0,first_factors:indices.map(()=>0)};
  const A=12460+83338*indices[0],B=83338,seg=2000000, maxBits=Math.max(A,B).toString(2).length;
  const expD=new Array(maxGap+1).fill(1);
  for(let left=low;left<high;left+=seg){
    const right=Math.min(high,left+seg),flags=new Uint8Array(right-left);
    for(const p of pr){if(p*p>=right)break;for(let i=Math.max(p*p,Math.ceil(left/p)*p);i<right;i+=p)flags[i-left]=1;}
    for(let p=left;p<right;p++)if(!flags[p-left]){
      result.primes_tested++;
      if(p===2||p===5)continue;
      if(83339%p===0){for(let i=0;i<indices.length;i++)if(!result.first_factors[i]&&certificate(p,indices[i]))result.first_factors[i]=p;continue;}
      let v=1,g=1,base=10%p;
      for(let b=0;b<maxBits;b++){
        if((A>>>b)&1)v=mul(v,base,p);
        if((B>>>b)&1)g=mul(g,base,p);
        base=mul(base,base,p);
      }
      v=mul(35730%p,v,p);
      for(let i=1;i<=maxGap;i++)expD[i]=mul(expD[i-1],g,p);
      for(let i=0;i<indices.length;i++){
        if(v===p-1&&!result.first_factors[i]){if(!certificate(p,indices[i]))throw Error('exact quotient discrepancy');result.first_factors[i]=p;}
        if(i<gaps.length)v=mul(v,expD[gaps[i]],p);
      }
    }
  }
  return result;
}

export default extendedPrimeSieve;
