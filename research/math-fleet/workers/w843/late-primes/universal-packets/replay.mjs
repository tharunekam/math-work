function checkPackets() {
  const max=4097;
  const least=Array(max+1).fill(0);
  for(let p=2;p<=max;p++){
    if(least[p])continue;
    for(let n=p;n<=max;n+=p)if(!least[n])least[n]=p;
  }
  let primitive=0, affine=0, translations=0;
  for(let k=1;k<=2048;k++){
    for(let t=0;t<k;t++){
      const q=least[2*t+3];
      if(q<3||q>2*k+1||t%q!==((q-3)/2)%q)throw Error("odd packet omitted site");
      primitive++;
    }
  }
  let seed=1729;
  const next=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;};
  function mod(a,q){return (a%q+q)%q}
  function inv(a,q){for(let i=1n;i<q;i++)if(mod(a*i,q)===1n)return i;throw Error("nonunit");}
  for(let k=1;k<=80;k++){
    const ps=[];
    for(let p=3;p<=2*k+1;p+=2)if(least[p]===p)ps.push(BigInt(p));
    let fresh=2*k+2;while(least[fresh]!==fresh)fresh++;
    const stride=2n*BigInt(fresh);
    for(let test=0;test<32;test++){
      const start=BigInt(next()), classes=ps.map(q=>BigInt(next())%q);
      let shift=0n,period=1n;
      for(let i=0;i<ps.length;i++){
        const q=ps[i],standard=(q-3n)/2n;
        const desired=mod((classes[i]-start)*inv(stride,q)-standard,q);
        shift+=period*mod((desired-shift)*inv(period,q),q);
        period*=q;
      }
      for(let t=0;t<k;t++){
        const value=start+stride*(shift+BigInt(t));
        if(!ps.some((q,i)=>value%q===classes[i]))throw Error("translated CRT packet omitted site");
        affine++;
      }
      translations++;
    }
  }
  return {odd_packets_through_width:2048,primitive_sites:primitive,
    affine_widths_through:80,crt_translations:translations,affine_sites:affine};
}

process.stdout.write(JSON.stringify(checkPackets(), null, 2)+"\n");
