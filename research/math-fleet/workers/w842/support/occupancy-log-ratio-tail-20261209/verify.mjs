function verify(){
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 function exact(E,r,q){
  E=BigInt(E);r=BigInt(r);q=BigInt(q);
  const N=q-E+1n,M=6n*q+E;
  let a=(N-r)**2n,b=N**2n;
  for(let j=1n;j<=6n;j++){a*=(M+j)**3n;b*=(M-r+j)**3n}
  return a-b;
 }
 function mul(a,b){const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c}
 function poly(E,r,q){const N=BigInt(q-E+1),M=BigInt(6*q+E),R=BigInt(r);let a=[1n],b=[1n];for(let k=0;k<2;k++){a=mul(a,[N-R,1n]);b=mul(b,[N,1n])}for(let j=1n;j<=6n;j++)for(let k=0;k<3;k++){a=mul(a,[M+j,6n]);b=mul(b,[M-R+j,6n])}return a.map((x,i)=>x-b[i])}
 let tests=0,prior=0,priorSaving=0,polyPass=0,kernel=0;
 const rows=[];
 for(let rr=1;rr<=513;rr++){
  const E=74;assert(rr<=7*E-5,"offset condition");
  const old=Math.max(E+rr+1,Math.ceil((10*E+9*rr)/3));
  let lo=E+rr,hi=old;assert(exact(E,rr,hi)>=0n,"upper bracket");tests++;
  while(lo<hi){const mid=Math.floor((lo+hi)/2);tests++;if(exact(E,rr,mid)>=0n)hi=mid;else lo=mid+1}
  const Q=lo;assert(exact(E,rr,Q)>=0n,"threshold");tests++;
  assert(Q>E+rr && exact(E,rr,Q-1)<0n,"strict lower bracket");tests++;
  for(const d of [1,2,10,100,1000]){assert(exact(E,rr,Q+d)>0n,"tail regression");tests++}
  const coeff=poly(E,rr,Q);assert(coeff[0]===exact(E,rr,Q),"constant coefficient");
  if(coeff.every(x=>x>=0n))polyPass++;
  if(rr<=214){assert(coeff.every(x=>x>=0n),"previous coefficient criterion");prior++;priorSaving+=old-Q}
  rows.push({r:rr,Q,old});
 }
 assert(priorSaving===36120,"prior aggregate");
 // Pointwise cross-multiplication underlying the integral proof.
 for(let x=1n;x<=10n;x++)for(let y=x+1n;y<=20n;y++)for(let s=0n;s<=10n;s++)for(let t=s;t<=20n;t++){
  const diff=(x+t)*(y+s)-(x+s)*(y+t);
  assert(diff===(y-x)*(t-s)&&diff>=0n,"cross-ratio");kernel++;
 }
 return {E:74,rows:rows.length,priorRows:prior,additionalAbstractRows:rows.length-prior,priorSaving,allSaving:rows.reduce((s,v)=>s+v.old-v.Q,0),directTests:tests,coefficientCertificates:polyPass,crossRatioChecks:kernel,samples:[1,43,55,100,150,181,214,300,400,513].map(i=>rows[i-1]),rowsData:rows};
}
console.log(JSON.stringify(verify(),null,2));
