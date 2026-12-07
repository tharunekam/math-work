export function repeatedTerminalSegment(low,high) {
  if(!Number.isSafeInteger(low)||!Number.isSafeInteger(high)||low<1||high<low||high>1000000000||high-low>1000000)throw Error("invalid cofactor interval");
  const n=high-low+1, rem=new Uint32Array(n), largest=new Uint32Array(n), C=new Array(n).fill(0n);
  const scales=[1n];for(let j=1;j<=11;j++)scales.push(scales[j-1]*10n);
  function append(i,p,e) { C[i]=(C[i]*scales[String(p).length]+BigInt(p))*scales[String(e).length]+BigInt(e);largest[i]=p; }
  for(let i=0;i<n;i++){rem[i]=low+i;largest[i]=1;}
  const bound=Math.floor(Math.sqrt(high)),marked=new Uint8Array(bound+1);
  for(let p=2;p<=bound;p++){if(marked[p])continue;for(let d=p*p;d<=bound;d+=p)marked[d]=1;
    for(let i=(p-low%p)%p;i<n;i+=p){let e=0;while(rem[i]%p===0){rem[i]/=p;e++;}if(e)append(i,p,e);}
  }
  const out={low,high,prefixes:n,exponent_pairs:0,nonempty_widths:0,upper_crossings:0,integer_crossings:[],prime_witnesses:[]};
  for(let i=0;i<n;i++) {
    if(rem[i]>1)append(i,rem[i],1);
    const F=BigInt(low+i), c=C[i], qmin=BigInt(largest[i]+1), budget=100n*c+11n;
    let lowerPower=qmin*qmin;
    for(let e=3n;;e++,lowerPower*=qmin){
      if(F*lowerPower>budget*e)break;
      if(((low+i)%2===0&&e%2n!==0n)||((low+i)%5===0&&e%5n!==0n))continue;
      out.exponent_pairs++;
      const B=scales[String(e).length],cap=budget*e/F;
      for(let lo10=1n;lo10**(e-1n)<=cap;lo10*=10n){
        const place=10n*lo10;
        let lo=lo10>qmin?lo10:qmin,hi=place-1n;
        if(lo>hi||lo**(e-1n)>cap)continue;
        out.nonempty_widths++;
        const T=c*B*place+e,above=q=>F*q**e>=B*q+T;
        if(!above(hi))continue;
        out.upper_crossings++;
        while(lo<hi){const m=(lo+hi)>>1n;if(above(m))hi=m;else lo=m+1n;}
        if(F*lo**e!==B*lo+T)continue;
        let isPrime=lo>=2n;for(let d=2n;d*d<=lo&&isPrime;d++)if(lo%d===0n)isPrime=false;
        const hit={F:Number(F),C:String(c),q:String(lo),exponent:Number(e),value:String(F*lo**e),prime:isPrime};
        out.integer_crossings.push(hit);if(isPrime)out.prime_witnesses.push(hit);
      }
    }
  }
  return out;
}
