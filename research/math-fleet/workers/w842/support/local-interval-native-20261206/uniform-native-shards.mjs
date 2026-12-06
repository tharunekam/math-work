import {denseUpper} from './uniform-626.mjs';
const [lo,hi]=process.argv.slice(2).map(Number);
let max=0,at=0;
for(let S=lo;S<=hi;S++){
  const u=denseUpper(S);
  if(u>max){max=u;at=S;}
}
console.log(JSON.stringify({lo,hi,exactCases:hi-lo+1,maximumMillionths:max,firstMaximum:at}));
