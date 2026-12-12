// Exact integer relaxation, not geometric realizability.
function solve(cap,max){
  const best=Array.from({length:46},()=>Array(cap+1).fill(-Infinity));
  best[0][0]=0;
  for(let h=1;h<=45;h++)for(let c=0;c<=cap;c++)for(let m=1;m<=max&&m<=h;m++){
    const cost=m<=3?0:m===4?3:m;
    if(c>=cost)best[h][c]=Math.max(best[h][c],best[h-m][c-cost]+m*(m-1)/2);
  }
  return Math.max(...best[45]);
}
const result=[solve(12,5),solve(10,8),solve(6,5),solve(4,4)];
if(result.join(',')!=='54,64,49,46')throw Error('projection pair bounds');
console.log(JSON.stringify(result));
