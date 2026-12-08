'use strict';
const a=24n;
const guards={
  dimensionLinear: 23n*a>=552n,
  enoughInitialOrder: 2n**a>=40n,
  squareRootBase:(6n*a*(a+2n))**2n<=2n**a,
  squareRootStep:((a+1n)*(a+3n))**2n<2n*(a*(a+2n))**2n,
  linearBase:50n*a*(a+7n)<=2n**a,
  linearStep:(a+1n)*(a+8n)<2n*a*(a+7n),
  finalCoefficient:25n*(23n*30n+25n+3n)<5n*24n*150n,
  binaryEmbedding:3n**40n<2n**64n
};
if(!Object.values(guards).every(Boolean))throw Error(JSON.stringify(guards));
let intervals=0;
for(let b=24n; b<=4096n; b++){
  if((6n*b*(b+2n))**2n>2n**b || 50n*b*(b+7n)>2n**b ||
     5n*b>(2n**b)*(3n*b-69n))throw Error('power guard '+b);
  intervals++;
}
console.log(JSON.stringify({guards,validatedDyadicIndices:intervals},null,2));
