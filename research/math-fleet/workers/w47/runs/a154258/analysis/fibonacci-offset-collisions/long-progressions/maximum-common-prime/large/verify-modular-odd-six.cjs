const verify = (maxModulus) => {
  function fibonacciPair(n, modulus) {
    if (n === 0) return [0, 1 % modulus];
    const [a, b] = fibonacciPair(Math.floor(n / 2), modulus);
    const c = (a * ((2*b - a + modulus) % modulus)) % modulus;
    const d = (a*a + b*b) % modulus;
    return n % 2 === 0 ? [c, d] : [d, (c+d) % modulus];
  }
  function period(modulus) {
    let a=0, b=1, n=0;
    do {
      [a,b] = [b,(a+b)%modulus];
      n++;
      if(n>modulus*modulus) throw Error('state did not return');
    } while(a!==0 || b!==1);
    return n;
  }
  const coordinates=[[11,4],[13,4],[14,4],[11,8],[13,8],[14,8]];
  const examples=[], rows=[];
  let checkedWitnesses=0;
  for(let M=1;M<=maxModulus;M++){
    const T=2*M, P=period(T);
    const factors=[1,2,3,5];
    for(const h of factors){
      const j=P*h-2;
      if(j<0) throw Error('period too small');
      const fib=n=>fibonacciPair(n,T)[0];
      const r=fib(6*j+11), s=fib(3*j+4), step=fib(6*j+12);
      if(r!==1 || s!==T-1 || step!==0)throw Error('backwards recurrence failure, M='+M);
      const shifted=coordinates.map(([a,b])=>{
        const u=fib(6*j+a), v=fib(3*j+b);
        if(u%2===0 && v%2===0) throw Error('ineligible coordinates');
        return (u+v*v)%T;
      });
      if(!shifted.every(x=>x===2%T))throw Error('wrong residue');
      checkedWitnesses+=6;
    }
    rows.push([M,P]);
    if([1,2,3,4,5,7,11,16,31,32,64,97,128,251,256,512,1000].includes(M))
      examples.push({modulus:M,period_mod_twice:P,family_parameter:P-2,step_index:6*(P-2)+12});
  }
  return {moduli:maxModulus,specializations:4*maxModulus,individual_Fibonacci_pairs:checkedWitnesses,largest_observed_period:Math.max(...rows.map(r=>r[1])),examples};
};
const result=verify(1000);
console.log(JSON.stringify(result,null,2));
