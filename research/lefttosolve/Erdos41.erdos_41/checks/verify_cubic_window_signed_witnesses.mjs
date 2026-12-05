// Exact integer checks of the signed-window witness count and maximum number of losses per bad rank.
import assert from "node:assert/strict";
function ceilingCubeRoot(n){
  let k=Math.floor(Math.cbrt(n));
  while(k*k*k<n)k++;
  while((k-1)**3>=n)k--;
  return k;
}
function verify(N,h){
  const alpha=7,H=12*alpha*N*N*h, E=Math.floor(H/4);
  assert(H<=alpha*N**3/4&&h>=2&&Number.isSafeInteger(H));
  const degrees=Array(N+1).fill(0), bad=new Set();
  for(let n=0;n<Math.floor(N/4096);n++)bad.add(5*N/8+13*n);
  let total=0,surviving=0;
  const value=n=>alpha*n**3 + (n%2===0?E:-E);
  for(let i=N/2;i<=9*N/16;i++)for(let j=5*N/8;j<=11*N/16;j++){
    const cub=i**3+j**3, first=ceilingCubeRoot(cub);
    for(let k=first;(k-h)**3<=cub;k++){
      assert(i<j&&j<k&&k<N);degrees[i]++;degrees[j]++;degrees[k]++;total++;
      if(![i,j,k].some(n=>bad.has(n))){
        assert(Math.abs(value(i)+value(j)-value(k))<=H);
        surviving++;
      }
    }
  }
  assert(total>=N*N*h/512&&surviving>=N*N*h/1024);
  assert(Math.max(...degrees)<=4*N*h);
  return {N,h,total,removed:total-surviving,maxRankIncidence:Math.max(...degrees)};
}
console.log(JSON.stringify([verify(256,2),verify(1024,4),verify(4096,8)].map(x=>x)));
