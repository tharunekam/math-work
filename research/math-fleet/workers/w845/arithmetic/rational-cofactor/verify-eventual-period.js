"use strict";
// Direct integer partitions, followed only by residue-bucket parity tests.
// The proof of the projection permits arbitrary signs at the periodic tail's residue zero.
function verify(c){
  const N=Math.max(...c.degrees),D=c.D,K=9;
  if(!Number.isSafeInteger(D)||D<2||new Set(c.degrees).size!==c.degrees.length)throw Error("bad witness");
  function parts(except){
    const a=Array(N+1).fill(0n);a[0]=1n;
    for(let k=1;k<=K;k++)if(k!==except)for(let n=k;n<=N;n++)a[n]+=a[n-k];
    return a;
  }
  const periodic=new Uint8Array(20160+45);periodic[0]=1;
  for(let k=1;k<=9;k++)for(let n=k;n<periodic.length;n++)periodic[n]=(periodic[n]+periodic[n-k])%4;
  for(let n=0;n<45;n++)if(periodic[n]!==periodic[n+20160])throw Error("ordinary period state");
  const u=parts(0);let rhs=0n;
  for(const n of c.degrees){if(u[n]%2n)throw Error("odd-parity site");rhs^=(u[n]/2n)%2n;}
  if(rhs!==1n)throw Error("no contradiction on the right");
  for(let j=0;j<45;j++){let t=0n;for(const n of c.degrees)if(n>=j)t^=u[n-j]%2n;if(t)throw Error("homogeneous term");}
  const odd=x=>{while(x%2===0)x/=2;return x;};let tested=0;
  for(let k=1;k<=9;k++){
    const q=parts(k),h=Array(Math.floor(N/k)+1).fill(0);
    for(const n of c.degrees)for(let j=0;k*j<=n;j++)h[j]^=Number(q[n-k*j]%2n);
    for(let d=1;d<=D;d++){
      if(315%(odd(k)*odd(d))!==0)continue;
      const bins=Array(d).fill(0);
      for(let j=0;j<h.length;j++)bins[j%d]^=h[j];
      if(bins.some(x=>x))throw Error("uncancelled periodic row "+k+" length "+d);
      tested+=d;
    }
  }
  return {D,through:N,observations:c.degrees.length,homogeneousColumns:45,periodicColumns:tested,rhsParity:Number(rhs),allColumnsCancel:true};
}
module.exports={verify};