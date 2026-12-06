"use strict";
// Rebuild every coefficient over BigInt directly from the original eight
// unknown tails and the partially free first row. No numerical LP code.
function check(base,stem,certificate,kind,B=83,F=91,C=97,N=136) {
 if(N>=2*(B+1))throw Error('nonlinear');const y=certificate.y.map(BigInt);if(y.length!==N-B)throw Error('bad length');
 const fix=stem.map((w,i)=>w.slice(0,Math.floor(B/(i+1))));fix[0]=base[0].slice(0,F);
 function mult(words,stop,omit=-1){
  let a=Array(stop+1).fill(0n);a[0]=1n;
  for(let row=0;row<9;row++)if(row!==omit){const k=row+1,g=Array(stop+1).fill(0n);
   for(let n=0;n<=stop;n++)for(let j=0;j*k<=n&&j<=words[row].length;j++)g[n]+=(j===0||words[row][j-1]==='+'?1n:-1n)*a[n-k*j];a=g;
  }return a;
 }
 const c0=mult(fix,N),target=mult(base,C),co=fix.map((_,k)=>mult(fix,N-B-1,k));for(let j=0;j<=B;j++)if(c0[j]!==target[j])return false;
 const fresh=[];for(let d=B+1;d<=N;d++)for(let k=1;k<=9;k++)if(d%k===0&&(k>1||d>F))fresh.push({d,k,val:0n});
 const floorHalf=n=>n>=0n?n/2n:-((-n+1n)/2n),ceilHalf=n=>-floorHalf(-n);let left=0n,cap=0n;
 for(let n=B+1;n<=N;n++){
  const v=y[n-B-1];let total=0n;
  for(const f of fresh)if(f.d<=n){const w=co[f.k-1][n-f.d];total+=w;f.val+=v*w;}
  const sum=c0[n]+total,lo=ceilHalf(sum-(n<=C?target[n]:1n)),hi=floorHalf(sum-(n<=C?target[n]:-1n));
  if(hi<lo||hi>lo+1n)throw Error('invalid interval');
  if(kind==='signed'){left+=v*(2n*lo-total+(hi>lo?1n:0n));if(hi>lo)cap+=v<0n?-v:v;}
  else if(kind==='binary'){left+=v*lo;if(hi>lo&&v<0n)cap-=v;}
  else throw Error('unknown certificate');
 }
 for(const f of fresh)if(kind==='signed')cap+=f.val<0n?-f.val:f.val;else if(f.val>0n)cap+=f.val;
 return String(left)===certificate.left&&String(cap)===certificate.bound&&(kind==='signed'?(left<0n?-left:left)>cap:left>cap);
}
module.exports={check};