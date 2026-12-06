"use strict";
function verify(packet) {
  const {D,answers}=packet;
  const odd=x=>{while(x%2===0)x/=2;return x;};
  if(!answers.every(a=>Array.isArray(a.degrees)))throw Error("incomplete coverage");
  for(let d=1;d<=D;d++)if(315%odd(d)===0&&!answers.some(a=>a.period1%d===0))throw Error("missing first period");
  const N=Math.max(...answers.map(a=>Math.max(...a.degrees)));
  function parts(except){const v=Array(N+1).fill(0n);v[0]=1n;
    for(let k=1;k<=9;k++)if(k!==except)for(let n=k;n<=N;n++)v[n]+=v[n-k];return v;}
  const full=parts(0),partsWithout=Array.from({length:9},(_,j)=>parts(j+1).map(x=>Number(x%2n)));
  const results=[];
  for(const branch of answers){
    const W=branch.degrees;
    if(W.some(n=>!Number.isInteger(n)||n<0)||new Set(W).size!==W.length)throw Error("invalid positions");
    let rhs=0n,count=0;for(const n of W){if(full[n]%2n)throw Error("odd site");rhs^=(full[n]/2n)%2n;}
    if(rhs!==1n)throw Error("even right side");
    for(let j=0;j<45;j++){let t=0n;for(const n of W)if(n>=j)t^=full[n-j]%2n;if(t)throw Error("transient contribution");}
    for(let k=1;k<=9;k++){const q=partsWithout[k-1],h=new Uint8Array(Math.floor(Math.max(...W)/k)+1);
      for(const n of W)for(let j=0;k*j<=n;j++)h[j]^=q[n-k*j];
      for(let d=1;d<=D;d++)if(315%(odd(k)*odd(d))===0 && (k!==1 || branch.period1%d===0)){
        const col=new Uint8Array(d);for(let j=0;j<h.length;j++)col[j%d]^=h[j];
        if(col.some(x=>x!==0))throw Error("period "+d+" row "+k);count+=d;
      }
    }
    results.push({firstRowPeriod:branch.period1,through:Math.max(...W),observations:W.length,homogeneousColumns:45,periodicColumns:count,rhs:1});
  }
  return {maxEventuallyPeriodicRowLengthExcluded:D,allBranchesVerify:true,branches:results};
}
module.exports={verify};