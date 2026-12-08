'use strict';
const div=(a,b)=>(a+b-1n)/b;
const guards={
  thirdDegreeBudget:11n*64n*16n+255n*16n<255n*64n,
  quarterDegreeBudget:64n*6n+7n*6n<7n*64n,
  thirdBinomialBase:511n*3n<2n**11n,
  quarterBinomialBase:127n*3n<2n**9n,
  thirdHammingEntropy:3n**192n<2n**305n,
  quarterHammingEntropy:3n**12n>2n**19n,
  bracketBase:4n*4096n**2n<2n**64n,
  bracketGrowth:4097n**128n<2n*4096n**128n
};
if(!Object.values(guards).every(Boolean)) throw Error('constant guard');
let instances=0;
for(let n=1024n;n<=65536n;n++){
  const m=n*(n-1n)/2n;
  if(2n*n*(n/1024n)*255n>m || 2n*n*(n/256n)*63n>m ||
     div(m,16n)>m/16n+1n || div(m,6n)>m/6n+1n) throw Error(String(n));
  instances++;
}
console.log(JSON.stringify({guards,firstOrder:1024,lastOrder:65536,checkedOrders:instances},null,2));
