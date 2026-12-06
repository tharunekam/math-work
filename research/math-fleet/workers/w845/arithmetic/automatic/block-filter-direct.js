"use strict";

// Independent replay using p U = (1-z)^k Y and exact BigInt arithmetic.
// node block-filter-direct.js 8
function replay(k) {
  if(!Number.isInteger(k)||k<2||k>8)throw Error("order must be from 2 to 8");
  const limit=14, d=[1n];
  for(let j=1;j<=k;j++)d.push(-d[j-1]*BigInt(k-j+1)/BigInt(j));
  const initial=[];
  for(let code=0;code<3**k;code++) {
    let x=code;const y=[1n],b=[1n];
    for(let n=1;n<=k;n++){
      y[n]=BigInt(x%3-1);x=Math.floor(x/3);
      b[n]=0n;for(let j=0;j<=n;j++)b[n]+=d[j]*y[n-j];
    }
    initial.push([y,b]);
  }
  let tested=0,longest=k,maximumShifted=0,checks=0;
  const levels=Array(limit+1).fill(0);
  for(let mask=0;mask<2**k;mask++){
    const input=[1n];for(let n=1;n<=k;n++)input[n]=(mask>>(n-1))&1?1n:-1n;
    for(const [prefix,b] of initial){
      const p=[1n];
      for(let n=1;n<=k;n++){
        let v=b[n];for(let j=0;j<n;j++)v-=p[j]*input[n-j];p[n]=v;
      }
      if(k===2){
        if([p[0],p[0]+p[1],p[1]+p[2],p[2]].every(v=>v*v<=1n))continue;
      }else if(p.reduce((a,b)=>a+b,0n)===0n)continue;
      tested++;
      const y=prefix.slice();
      let degree=k;while(degree>0&&p[degree]===0n)degree--;
      const lag=k-degree;
      function next(n){
        longest=Math.max(longest,n-1);maximumShifted=Math.max(maximumShifted,n-1+lag);
        if(n>limit)throw Error("surviving prefix through index 14");
        let residual=0n;
        for(let j=1;j<=k;j++)residual+=p[j]*input[n-j]-d[j]*y[n-j];
        for(const u of [-1n,1n]){
          checks++;const v=residual+u;if(v*v>1n)continue;
          input[n]=u;y[n]=v;levels[n]++;
          next(n+1);
        }
      }
      next(k+1);
    }
  }
  return {k,inspected:6**k,tested,checks,longest,maximumShifted,levels};
}
if(typeof module!=="undefined"){module.exports={replay};if(require.main===module)console.log(JSON.stringify(replay(Number(process.argv[2]||8)),null,2));}
