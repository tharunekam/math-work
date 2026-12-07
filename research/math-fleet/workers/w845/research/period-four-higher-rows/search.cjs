'use strict';
function run(lo,hi,alphabet=4,H=160) {
  const rowPattern=(k)=>alphabet===8?[1,(k&1)?-1:1,(k&2)?-1:1,(k&4)?-1:1]:[[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]][k];
  const first=Array(H+1).fill(0);first[0]=1;
  const hist={},a=new Int8Array(H+1);
  let cases=0,visits=0,max=-1,maxCodes=[],bestWord=null;
  function solve(f,idx){
    let best=0,word="";
    a[0]=1;
    function depth(n){
      if(n>H)return;
      let z=0;for(let j=0;j<n;j++)z+=a[j]*f[n-j];
      for(let v=-1;v<=1;v+=2)if(Math.abs(z+v)<=1){
        a[n]=v;visits++;
        if(n>best){best=n;if(n>max)word=Array.from(a.slice(0,n+1),k=>k===1?'+':'-').join('');}
        depth(n+1);
      }
    }
    depth(1);++cases;hist[best]=(hist[best]||0)+1;
    if(best>max){max=best;maxCodes=[idx];bestWord=word;}else if(best===max)maxCodes.push(idx);
  }
  function grow(w,prev,prefix){
    if(w===10){solve(prev,prefix);return;}
    const span=alphabet**(9-w);
    const next=new Float64Array(H+1);
    for(let k=0;k<alphabet;k++){
      const code=prefix*alphabet+k;
      if((code+1)*span<=lo||code*span>=hi)continue;
      const [_,x,y,z]=rowPattern(k);
      for(let t=0;t<=H;t++)
        next[t]=prev[t]+(t>=w?x*prev[t-w]:0)+(t>=2*w?y*prev[t-2*w]:0)+(t>=3*w?z*prev[t-3*w]:0)+(t>=4*w?next[t-4*w]:0);
      grow(w+1,next,code);
    }
  }
  // Sum of all unsigned higher-row coefficients through H bounds every integer sum in the DFS.
  const unsigned=first.slice();for(let w=2;w<=9;w++)for(let n=w;n<=H;n++)unsigned[n]+=unsigned[n-w];
  const integerBound=unsigned.reduce((s,x)=>s+x,0);
  if(!Number.isSafeInteger(integerBound))throw Error('integer bound');
  grow(2,first,0);if(cases!==hi-lo)throw Error('family coverage');
  return {alphabet,H,lo,hi,cases,visits,max,maxCodes,bestWord,integerBound,hist};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(...process.argv.slice(2).map(Number)),null,2));
