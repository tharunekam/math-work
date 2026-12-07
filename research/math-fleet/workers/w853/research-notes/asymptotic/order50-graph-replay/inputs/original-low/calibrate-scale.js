"use strict";
function profile(n) {
  let a=Array(n).fill(2);
  for(let k=0;k<72;k++){
    let total=0, weighted=0, left=0;
    for(let i=0;i<n;i++){total+=a[i];weighted+=i*a[i];}
    const next=[];
    for(let i=0;i<n;i++){next.push(Math.sqrt(n*n*a[i]/weighted));left+=a[i];weighted+=2*left-total;}
    a=next;
  }
  return a.map((v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}
function certifyScale(a) {
  const n=a.length, D=BigInt(n*n)*1000000000000000000n;
  const mat=a.map((x,i)=>a.map((y,j)=>x*y*BigInt(Math.abs(i-j))));
  const rows=mat.map(r=>r.reduce((s,t)=>s+t,0n)),minimum=(x,y)=>x<y?x:y;
  const lo=rows.reduce(minimum), hi=rows.reduce((x,y)=>x>y?x:y);
  let joint=hi;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)joint=minimum(joint,mat[i].reduce((s,w,k)=>s+minimum(w,mat[j][k]),0n));
  // B=joint/hi is a lower bound on the common mass of any two row-normalized rows.
  // R=hi/lo and X <= RB/(1-R(1-B)) = joint/(lo-hi+joint).
  const den=lo-hi+joint, F=1000001n, G=1000000n;
  if(den<=0n||hi*joint*G*G>D*den*F*F||joint*D*G*G>lo*den*F*F)throw Error('profile ratio not certified');
  return {n,minRaw:String(lo),maxRaw:String(hi),overlapNumerator:String(joint),denominator:String(D),ratioBound:'1000001/1000000'};
}
module.exports={profile,certifyScale};