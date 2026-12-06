"use strict";
function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}

function verify(first,last){
 const rows=[],U=1000000000n,F=1000000n,E=1000001n;
 for(let n=first;n<=last;n++){
  const a=approximate(n),asc=a.slice().sort((x,y)=>x<y?-1:x>y?1:0),sum=[0n],N=BigInt(n);
  for(const x of asc)sum.push(sum[sum.length-1]+x);
  const counts=Array.from({length:n},(_,i)=>Array.from({length:n},(_,d)=>d===0?1:Number(i>=d)+Number(i+d<n)));
  let best=null,at=[];for(let i=0;2*i<n;i++)for(let j=i;j<n;j++){
   const c=Array(5).fill(0);for(let d=1;d<n;d++)c[counts[i][d]+counts[j][d]]++;
   let remaining=n-(i===j?1:2),h=0n;for(let k=4;k>=0&&remaining>0;k--){for(let t=0;t<c[k]&&remaining>0;t++){h+=sum[remaining];remaining-=k;}}
   const value=h*(a[i]<a[j]?a[i]:a[j])*F*F*U/(N*N*U*U*E*E);
   if(best===null||value<best){best=value;at=[i,j];}
  }rows.push({order:n,overlap:Number(best),pair:at});
 }
 return {orders:[first,last],unit:1000000000,overlap:Math.min(...rows.map(r=>r.overlap)),rows};
}
module.exports={verify};