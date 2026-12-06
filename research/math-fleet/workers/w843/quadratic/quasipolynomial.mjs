function allCutoffs(max) {
 const sieve=new Uint8Array(max+1);for(let n=2;n*n<=max;n++)if(!sieve[n])for(let i=n*n;i<=max;i+=n)sieve[i]=1;
 const maxDegree=4*BigInt(max).toString(2).length+1, coeff=Array(maxDegree+1).fill(0n);
 coeff[0]=1n;
 let primeCount=0,period=1n,phi=1n,tilted=1n,cutoffs=0,last=[],budgetTests=0;
 const samples=new Set([1,2,3,4,5,11,31,61,97,137,251,541,997,2003,5003,max]);
 for(let x=1;x<=max;x++){
   const X=BigInt(x);
   if(x>=2&&!sieve[x]){primeCount++;for(let j=maxDegree;j>=0;j--)coeff[j]=X*coeff[j]+(j?coeff[j-1]:0n);period*=X;phi*=X-1n;tilted*=X+2n;}
   const k=2*X.toString(2).length,d=2*k+1;let trunc=0n,N=0n,C=1n;
   for(let j=0;j<=d&&j<=primeCount;j++){if(j)C=C*BigInt(primeCount-j+1)/BigInt(j);N+=C;trunc+=j%2?-coeff[j]:coeff[j];}
   const pow=2n**BigInt(d+1),length=2n*X*N+1n,termBudget=BigInt(d+1)*(X+1n)**BigInt(d);
   if(2n*X**3n>pow||phi*X<period||tilted>X*X*period||2n*X*trunc<period||N>termBudget||length*trunc<=N*period)throw Error("quasipolynomial estimate fails at "+x);
   budgetTests+=6;cutoffs++;
   if(samples.has(x))last.push({x,primeCount,d,subsets:N.toString(),sharper_witness_length:length.toString(),explicit_uniform_length:(2n*X*termBudget+1n).toString()});
 }
 return {method:"Integer Euler numerators and binomial recurrences, with no floating-point estimates",minimum_cutoff:1,maximum_cutoff:max,cutoffs,individual_inequalities:budgetTests,final_prime_count:primeCount,samples:last};
}

console.log(JSON.stringify(allCutoffs(10000),null,2));
