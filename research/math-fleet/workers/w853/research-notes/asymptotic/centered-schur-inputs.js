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
const u=1000000000n,e=1000001n,g=1000000n;
function ceil(a,b){return a<0n?a/b:(a+b-1n)/b;}
function floor(a,b){return -ceil(-a,b);}
function verify(first,last,kmax=18){
 const upper=Array(2*kmax+1).fill(0n),centered=Array(kmax+1).fill(0n);
 for(let n=first;n<=last;n++){
 const w=approximate(n),N=BigInt(n),ls=Array.from({length:n},()=>Array(2*kmax+1).fill(0n)),hs=ls.map(r=>r.slice());
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){const v=w[i]*w[j]*BigInt(Math.abs(i-j)),a=u-ceil(v*e*e,N*u*g*g),b=u-floor(v*g*g,N*u*e*e);
 let la=u,ua=u,lb=u,ub=u;
 for(let p=1;p<=2*kmax;p++){[la,ua]=a>=0n?[floor(la*a,u),ceil(ua*a,u)]:[floor(ua*a,u),ceil(la*a,u)];[lb,ub]=b>=0n?[floor(lb*b,u),ceil(ub*b,u)]:[floor(ub*b,u),ceil(lb*b,u)];const low=p%2?la:a<=0n&&b>=0n?0n:la<lb?la:lb,high=p%2?ub:ua>ub?ua:ub;ls[i][p]+=low;hs[i][p]+=high;}
 }
 const avL=[],avU=[];for(let p=1;p<=2*kmax;p++){avL[p]=floor(ls.reduce((s,r)=>s+r[p],0n),N*N);avU[p]=ceil(hs.reduce((s,r)=>s+r[p],0n),N*N);if(avU[p]>upper[p])upper[p]=avU[p];}
 for(let p=1;p<=kmax;p++){let rows=0n;for(let i=0;i<n;i++){const a=ls[i][p],b=hs[i][p];const d=a>0n?a:b<0n?-b:0n;rows+=d*d;}
 const a=avL[p],b=avU[p],m=a*a>b*b?a*a:b*b,cap=avU[2*p]+ceil(m,u)-floor(2n*rows,N**3n*u);if(cap>centered[p])centered[p]=cap;}
 }
 return {first,last,unit:Number(u),upper:upper.map(Number),centered:centered.map(Number)};
}
module.exports={verify};
