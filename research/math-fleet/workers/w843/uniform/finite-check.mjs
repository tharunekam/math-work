function regression() {
  const gcd=(a,b)=>{a=Math.abs(a);while(b){[a,b]=[b,a%b];}return a;};
  const result={factorial:[],translation:[]};
  let D=1;
  for(let k=0;k<=6;k++) {
    D*=k+1;
    let pairs=0,candidates=0,furthest=0,negative=0;
    for(let n=1;n<=250;n++){
      let rem=n,w=0;
      for(let q=2;q<=rem;q++)if(rem%q===0){w++;while(rem%q===0)rem/=q;}
      if(w>k)continue;
      for(let a=-2*n;a<=2*n;a++) {
        pairs++;if(a<0)negative++;
        const t=((1-a)%D+D)%D;
        let found=false;
        for(let j=0;j<=k;j++){
          const i=t+j*D;candidates++;
          if(i<0||i>=(k+1)*D)throw Error('index outside interval');
          if(gcd(a+i,n)===1){furthest=Math.max(furthest,i);found=true;break;}
        }
        if(!found)throw Error('factorial interval missed');
      }
    }
    result.factorial.push({k,bound:(k+1)*D,signed_origins:pairs,negative_origins:negative,candidates,furthest});
  }
  const primes=[2,3,5,7,11,13];
  for(let k=1;k<=primes.length;k++){
    const F=primes.slice(0,k),P=F.reduce((a,b)=>a*b,1);
    let checks=0,highest=0;
    for(let t=0;t<P;t++){
      let prefix=0,open=true;
      for(let j=1;j<=30;j++){
        const residue=F.some(p=>j%p===t%p);
        const nonunit=gcd(P-t+j,P)!==1;
        if(residue!==nonunit)throw Error('CRT translation disagrees');
        if(open&&residue)prefix++;else open=false;
        checks++;
      }
      if(open)throw Error('increase test interval');
      highest=Math.max(highest,prefix);
    }
    result.translation.push({cutoff:F.at(-1),distinct_assignments:P,compared_sites:checks,Y:highest});
  }
  return result;
}

console.log(JSON.stringify(regression(),null,2));
