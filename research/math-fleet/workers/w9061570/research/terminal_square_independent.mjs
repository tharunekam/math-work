export function independentTerminalSquare(low,high) {
  const counts={admissible_prefixes:0,ordered_size_survivors:0,decimal_widths:0,integer_crossings:[]};
  for(let f=low;f<=high;f++){
    if(f%4!==0||![2,3].includes(f%5))continue;
    counts.admissible_prefixes++;let rem=f, largest=1, encoded="";
    for(let p=2;p*p<=rem;p++){if(rem%p)continue;let a=0;while(rem%p===0){a++;rem/=p;}
      largest=p;encoded+=String(p)+String(a);}
    if(rem>1){largest=rem;encoded+=String(rem)+"1";}
    const F=BigInt(f),C=BigInt(encoded),lo=10n*C/F+1n,hi=(100n*(C+1n)-1n)/F;
    const lower=lo>BigInt(largest)?lo:BigInt(largest)+1n;if(lower>hi)continue;
    counts.ordered_size_survivors++;
    for(let D=10n;D<=10n*hi;D*=10n){
      let a=D/10n,b=D-1n;if(a<lower)a=lower;if(b>hi)b=hi;if(a>b)continue;
      counts.decimal_widths++;
      const rhs=(C*D)*10n+2n;
      while(a<b){const m=(a+b)/2n;if(F*m*m<10n*m+rhs)a=m+1n;else b=m;}
      if(F*a*a===10n*a+rhs)counts.integer_crossings.push([f,String(C),String(a)]);
    }
  }
  return counts;
}
