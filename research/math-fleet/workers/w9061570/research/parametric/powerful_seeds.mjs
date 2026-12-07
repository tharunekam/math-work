export function powerfulSeedPrefixes(limit) {
  if(!Number.isSafeInteger(limit)||limit<3||limit>100000000000)throw Error("unsupported prefix bound");
  const bound=Math.max(Math.ceil(Math.sqrt(limit)),Math.floor(limit/30000));
  const primes=[],composite=new Uint8Array(bound+1);
  for(let p=2;p<=bound;p++)if(!composite[p]){
    if(p!==2&&p!==5)primes.push(p);
    if(p*p<=bound)for(let d=p*p;d<=bound;d+=p)composite[d]=1;
  }
  const out=[], powers=[];
  function assess(n,singletons){
    const rows=powers.concat(singletons.map(p=>[p,1])).sort((a,b)=>a[0]-b[0]);
    const C=BigInt(rows.map(([p,a])=>String(p)+String(a)).join(""));
    const F=BigInt(n);
    if(100n*C<F&&F<=10000n*(C+1n))out.push([n,String(C)]);
  }
  function power(i,u,rad) {
    if(powers.length && u/rad>100*10**powers.length) {
      const extra=[],used=new Set(powers.map(x=>x[0]));
      function singles(start,n){
        assess(n,extra);
        if(u/rad<=100*10**(powers.length+extra.length+1))return;
        for(let j=start;j<primes.length;j++){
          const p=primes[j],next=n*p;if(next>limit)break;
          if(used.has(p))continue;extra.push(p);singles(j+1,next);extra.pop();
        }
      }
      singles(0,u);
    }
    for(let j=i;j<primes.length;j++){
      const p=primes[j];
      if(u*p*p>limit)break;
      for(let e=2,n=u*p*p;n<=limit;n*=p,e++){
        powers.push([p,e]);power(j+1,n,rad*p);powers.pop();
      }
    }
  }
  power(0,1,1);out.sort((a,b)=>a[0]-b[0]);
  if(out.some((x,i)=>i&&x[0]===out[i-1][0]))throw Error("duplicate factor decomposition");
  return out;
}
