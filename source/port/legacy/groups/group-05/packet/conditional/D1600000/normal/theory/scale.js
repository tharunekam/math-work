'use strict';
function certifyScale(a) {
 const n=a.length,S=10n**9n,N=BigInt(n),den=N*N*S*S,lo=(a,b)=>a<b?a:b,hi=(a,b)=>a>b?a:b;
 const t=a.map((v,i)=>a.map((w,j)=>v*w*BigInt(Math.abs(i-j)))),rows=t.map(r=>r.reduce((x,y)=>x+y,0n)),l=rows.reduce(lo),h=rows.reduce(hi);
 let q=h;for(let i=0;i<n;i++)for(let j=0;j<i;j++)q=lo(q,t[i].reduce((s,x,k)=>s+lo(x,t[j][k]),0n));
 const e=l-h+q,F=1000001n,G=1000000n;
 if(e<=0n||h*q*G*G>den*e*F*F||q*den*G*G>l*e*F*F)throw Error('natural scale factor');
 return {n,minRow:String(l),maxRow:String(h),common:String(q),den:String(den),ratio:'1000001/1000000'};
}
module.exports={certifyScale};
