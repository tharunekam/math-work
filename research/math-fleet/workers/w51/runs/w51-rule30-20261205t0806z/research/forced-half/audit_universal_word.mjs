function universalAudit() {
  let scalar=0,pred=0,wordChecks=0,updates=0;
  const examples=[];
  for(let p=1;p<=1024;p++){
    let k=0; while(2**k<2*p) k++;
    const x=2n**BigInt(k), P=BigInt(p);
    if((x+1n)**P>=2n*x**P)throw Error("binomial sufficient threshold");
    scalar++;
    for(const n of new Set([0,1,Math.floor(p/2),p])){
      if(n>p)continue;
      if((x-BigInt(n))*(x+1n)**BigInt(n)>x**(BigInt(n)+1n))throw Error("product invariant");
      pred++;
    }
  }
  for(let p=1;p<=12;p++)for(const [a,e,m] of [[0,0,1],[13,2,3]]){
    let k=0;while(2**k<2*p)k++;
    const h=k*p;
    let result;
    for(let i=0;i<Math.min(65536,2**h);i++){
      let maxHit=-1;let complete=true;
      for(let z=1;z<2**p;z++){
        let x=BigInt(a+2**e*m*i),hit=-1;
        for(let t=0;t<e+h;t++){
          const w=(z >>> (t%p))&1;
          if(t>=e&&w===1&&Number(x&1n)===((z>>>((t+1)%p))&1)){hit=t;break;}
          x=(x>>1n)^(x|((x<<1n)+BigInt(w)));
          updates++;
        }
        wordChecks++;
        if(hit<0){complete=false;break;}
        maxHit=Math.max(maxHit,hit);
      }
      if(complete){result={p,k,a,e,m,index:i,seed:a+2**e*m*i,latest_hit:maxHit,horizon:e+h};break;}
    }
    if(!result)throw Error("example search exhausted");
    examples.push(result);
  }
  return {scalar_periods:scalar,product_checks:pred,direct_word_checks:wordChecks,physical_updates:updates,examples};
}

console.log(JSON.stringify(universalAudit(),null,2));
