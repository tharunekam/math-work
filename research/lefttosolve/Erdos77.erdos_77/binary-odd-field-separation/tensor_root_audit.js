function auditIntegralRoots(){
  const denominator=1000000n, unit=10n**40n, terms=144;
  function compare(n,j){
    if(n===0n)return -1;
    if(n===denominator)return 1;
    const power=BigInt(j),a=n**power,b=denominator**power;
    let num=n,den=denominator,lo=0n;
    for(let l=0;l<terms;l++){
      lo+=unit*num/(den*BigInt(l*j+1));
      num*=a;den*=b;
    }
    const restNum=unit*num*b,restDen=den*BigInt(terms*j+1)*(b-a);
    const hi=lo+BigInt(terms)+(restNum+restDen-1n)/restDen;
    if(hi<unit)return -1;
    if(lo>unit)return 1;
    throw Error('increase fixed precision or number of terms');
  }
  const bounds=[];
  for(const j of [1,2,3,4,6,8,12,20]){
    let lo=0n,hi=denominator;
    while(hi-lo>1n){
      const middle=(lo+hi)/2n;
      if(compare(middle,j)<0)lo=middle;else hi=middle;
    }
    if(compare(lo,j)!==-1||compare(hi,j)!==1)throw Error('root bracket');
    bounds.push({j,lower_numerator:Number(lo),upper_numerator:Number(hi)});
  }
  return {denominator:Number(denominator),terms,scale:unit.toString(),bounds};
}
console.log(JSON.stringify(auditIntegralRoots(), null, 2));
