export function sieveR2(maxPrime, lastT, firstPrime=2, previous) {
  if (!Number.isInteger(maxPrime) || maxPrime>60000000 ||
      !Number.isInteger(lastT) || lastT<0 || firstPrime<2) throw Error("unsupported range");
  const factors=previous ? previous.slice(0,lastT+1) : Array(lastT+1).fill(0);
  if(factors.length!==lastT+1)throw Error("missing earlier coordinates");
  function pow(a,k,m) {
    let u=1;while(k){if(k%2)u=u*a%m;a=a*a%m;k=Math.floor(k/2);}return u;
  }
  function quotientMod(t,p) {
    const d=83339n,m=d*BigInt(p); let k=12460+83338*t,a=10n,u=1n;
    while(k){if(k%2)u=u*a%m;a=a*a%m;k=Math.floor(k/2);}
    const n=(35730n*u+1n)%m;if(n%d)throw Error("integrality");
    return n/d;
  }
  const composite=new Uint8Array(maxPrime+1);
  for(let p=2;p<=maxPrime;p++)if(!composite[p]){
    if(p*p<=maxPrime)for(let k=p*p;k<=maxPrime;k+=p)composite[k]=1;
    if(p<firstPrime||p===2||p===5)continue;
    if(83339%p===0){
      for(let t=0;t<=lastT;t++)if(!factors[t]&&quotientMod(t,p)===0n)factors[t]=p;
      continue;
    }
    const initial=35730*pow(10,12460,p)%p,step=pow(10,83338,p);
    let v=initial,hit=-1;
    for(let t=0;t<=lastT;t++){
      if(v===p-1){if(hit<0)hit=t;if(!factors[t])factors[t]=p;}
      v=v*step%p;
      if(v===initial){
        if(hit>=0)for(let j=hit+t+1;j<=lastT;j+=t+1)if(!factors[j])factors[j]=p;
        break;
      }
    }
  }
  for(let t=0;t<=lastT;t++)if(factors[t]&&quotientMod(t,factors[t])!==0n)
    throw Error("certificate failure at "+t);
  return factors;
}
if(import.meta.url===new URL(process.argv[1], 'file:').href) {
  const first=sieveR2(120000,4095,2);
  const deeper=sieveR2(60000000,255,120001,first);
  console.log(JSON.stringify({registered:'OeisA67599.conjecture.R2.H1',first,deeper},null,2));
}
