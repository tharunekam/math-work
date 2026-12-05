function checkCentered() {
  const least=new Int32Array(10000);
  for(let p=2;p<least.length;p++){
    if(least[p])continue;
    for(let i=p;i<least.length;i+=p)if(!least[i])least[i]=p;
  }
  function primeAfter(n){let i=n+1;while(least[i]!==i)i++;return i;}
  function inverse(a,p){for(let i=1n;i<p;i++)if((a*i)%p===1n)return i;throw Error("missing modular inverse");}
  function mod(a,q){return ((a%q)+q)%q;}
  function row(k){const m=Math.floor(k/2),b=primeAfter(k+1),c=primeAfter(b),primes=[];
    for(let p=3;p<=k+1;p+=2)if(least[p]===p)primes.push(p);
    primes.push(b,c);
    const chosen=q=>q===b?m:q===c?Math.max(0,m-1):m+(q-1)/2;
    return {m,b,c,primes,chosen};
  }
  let cases=0,sites=0,exceptional=0,affine=0;
  for(let k=1;k<=2048;k++){
    const {m,b,c,primes,chosen}=row(k),allowed=new Set(primes);
    if(!(k+1<b&&b<c&&b<=2*(k+1)&&c<=2*b))throw Error("Bertrand prime window failed");
    for(let t=0;t<k;t++){
      const d=Math.abs(2*t+1-2*m);
      const q=d===1?(t===m?b:c):least[d];
      if(!allowed.has(q)||mod(BigInt(t-chosen(q)),BigInt(q))!==0n)throw Error("centered packet failed");
      if(d===1)exceptional++;sites++;
    }
  }
  let seed=76543;
  const next=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;};
  for(let k=1;k<=80;k++){
    const {c,primes,chosen}=row(k);const stride=2n*BigInt(primeAfter(c));
    for(let rep=0;rep<32;rep++){
      const start=BigInt(next()),target=primes.map(p=>BigInt(next()%p));
      let shift=0n,period=1n;
      for(let i=0;i<primes.length;i++){
        const q=BigInt(primes[i]);
        const wanted=mod((target[i]-start)*inverse(stride,q)-BigInt(chosen(primes[i])),q);
        shift+=period*mod((wanted-shift)*inverse(period,q),q);
        period*=q;
      }
      for(let t=0;t<k;t++){
        const value=start+stride*(shift+BigInt(t));
        if(!primes.some((q,i)=>value%BigInt(q)===target[i]))throw Error("translated centered packet failed");
        affine++;
      }
      cases++;
    }
  }
  return {centered_widths_through:2048,primitive_sites:sites,exceptional_sites:exceptional,
    affine_widths_through:80,translated_packets:cases,affine_sites:affine};
}

process.stdout.write(JSON.stringify(checkCentered(), null, 2)+"\n");
