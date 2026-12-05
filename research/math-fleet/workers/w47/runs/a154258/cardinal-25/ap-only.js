'use strict';
const {generate,search} = require('./finite-cover.js');
// Compute the least Fibonacci pair period. Every proposed multiple and every
// quotient retained or rejected is tested by fast doubling modulo p.
const leastPeriod = p=>{
  function primes(n) {
    const out=[];
    for(let q=2;q*q<=n;q+=(q===2?1:2))if(n%q===0){
      out.push(q);while(n%q===0)n/=q;
    }
    if(n>1)out.push(n);return out;
  }
  function reset(n) {
    const m=BigInt(p);let a=0n,b=1n;
    for(const bit of n.toString(2)){
      const c=a*((2n*b-a+m)%m)%m, d=(a*a+b*b)%m;
      if(bit==='0'){a=c;b=d}else{a=d;b=(c+d)%m}
    }
    return a===0n&&b===1n;
  }
  const M=[p-1,2*(p+1),20].find(reset);
  if(M===undefined)throw Error("No certified period for "+p);
  let T=M;for(const q of primes(M))while(T%q===0&&reset(T/q))T/=q;
  const factors=primes(T);
  if(!reset(T)||factors.some(q=>reset(T/q)))throw Error("Invalid least period");
  return {p,M,T,factors};
};
function applyWholeProgressionCondition(data,budget) {
    const rows=data.classes.filter(([p]) => leastPeriod(p).factors.every(q => q<5 || q<=2*budget));
    return {...data,classes:rows};
}
module.exports = {leastPeriod,applyWholeProgressionCondition};
if(require.main===module){
    const [mode,parityArg,budgetArg,threeArg,fiveArg]=process.argv.slice(2);
    const parity=Number(parityArg),budget=Number(budgetArg);
    if(![0,1].includes(parity)||!Number.isInteger(budget)||budget<3||budget>40)throw Error('Invalid parameters');
    const original=generate(1000000000000000,parity,4), reduced=applyWholeProgressionCondition(original,budget);
    if(mode==='catalogue') {
        console.log(JSON.stringify(original.classes.map(([p])=>leastPeriod(p))));
    } else if(mode==='partition') {
        const three=Number(threeArg),five=Number(fiveArg);
        if(!Number.isInteger(three)||three< -1||three>2||!Number.isInteger(five)||five< -1||five>4)throw Error('Invalid partition');
        const r=search(reduced,budget,[157,503,2309],[[3,three],[5,five]],'deep');
        console.log(JSON.stringify({parity,budget,three,five,original:original.classes.length,retained:reduced.classes.length,...r}));
    } else throw Error('Use catalogue PARITY BUDGET or partition PARITY BUDGET THREE FIVE');
}
