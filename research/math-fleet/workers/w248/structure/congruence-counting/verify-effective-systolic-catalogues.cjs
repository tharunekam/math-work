'use strict';
// a+b lambda, with lambda^2=3 lambda+1.
const z=[0n,0n],one=[1n,0n],lambda=[0n,1n],invLambda=[-3n,1n];
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]],neg=x=>[-x[0],-x[1]];
const mul=(x,y)=>[x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+3n*x[1]*y[1]];
const sgn=n=>Number(n>0n)-Number(n<0n);
function sign(x){
 const a=2n*x[0]+3n*x[1],b=x[1];if(!a||sgn(a)===sgn(b)||!b)return a?sgn(a):sgn(b);
 return sgn(a)*sgn(a*a-13n*b*b);
}
const abs=x=>sign(x)<0?neg(x):x,cmp=(a,b)=>sign(add(a,neg(b)));
function power(x,n){if(n<0n)throw Error('negative power');let y=one;
 while(n){if(n%2n)y=mul(y,x);x=mul(x,x);n/=2n;}return y;}
function direct(terms){return sign(terms.reduce((s,[c,h])=>add(s,mul(c,power(h<0n?invLambda:lambda,h<0n?-h:h))),z));}
function boundedSign(termList){
 const ts=[...termList].sort((a,b)=>a[1]>b[1]?-1:a[1]<b[1]?1:0);
 if(!ts.length)return 0;
 let [c,h]=ts[0],tail=ts.slice(1).reduce((s,[v])=>add(s,abs(v)),z);
 for(let i=1;i<ts.length;i++){
  const [v,f]=ts[i];let shifted=c;
  if(sign(c)!==0){
   let remaining=h-f;
   while(remaining>0n&&cmp(abs(shifted),tail)<=0){shifted=mul(shifted,lambda);remaining--;}
   if(cmp(abs(shifted),tail)>0)return sign(shifted);
  }
  c=add(shifted,v);h=f;tail=add(tail,neg(abs(v)));
 }
 return sign(c);
}
function signs(){
 const coeffs=[[2n,-1n],[5n,2n],[-2n,0n],[1n,0n],[-1n,-2n]];
 let count=0;
 for(let a=-6;a<=6;a++)for(let b=-6;b<=6;b++)for(let c=-6;c<=6;c++){
  const exps=[2*a-b,c-b,-a+2*c,-2*a+b+c,0],ts=coeffs.map((v,i)=>[v,BigInt(exps[i])]);
  if(boundedSign(ts)!==direct(ts))throw Error('sign partition');count++;
 }
 const H=10n**200n;
 for(const k of [-1n,0n,1n]){
  const ts=[[one,H+2n],[[-3n,0n],H+1n],[[-1n,0n],H],[[k,0n],-H]];
  if(boundedSign(ts)!==Number(k))throw Error('exact high cancellation');
 }
 return {smallComparisons:count,unboundedGapCancellations:3};
}
function halfTests(){
 const I=[1n,0n,0n,1n],B=[3n,1n,1n,0n],D=[3n,2n,2n,-3n];
 const mm=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];
 const ss=(m,k)=>m.map(x=>k*x),det=m=>m[0]*m[3]-m[1]*m[2],tr=m=>m[0]+m[3],iv=p=>[p[3],-p[1],-p[2],p[0]];
 let P=I,checked=0,large=0;
 for(let j=1;j<=40;j++){
  P=mm(P,mm(B,B));
  const n=P[1]; // U_(2j) in B^(2j)
  const candidates=[[D,1n,n],[I,-1n,tr(P)]];
  for(const d of [2n,3n,5n,7n])if(tr(P)%d===0n)candidates.push([ss(I,d),-1n,tr(P)/d]);
  for(const [A,e,m] of candidates){
   const k=det(A),q=P,pi=iv(P);
   if(q.some((x,i)=>x-e*pi[i]!==m*A[i])||-e*tr(mm(P,A))!==m*k||ss(q,k).join()!==ss(mm(mm(A,P),A),-e).join())throw Error('cut identity');
   checked++;if(k!==1n&&k!==-1n)large++;
  }
 }
 return {cutIdentities:checked,nonunit:large};
}
function series(){
 const T=1200,N=Array(T+1).fill(0),D=Array(T+1).fill(0);
 for(let h=1;8*h<=T;h++){N[8*h]++;D[8*h]+=8;}
 for(let m=0;6+8*m<=T;m++){const t=6+8*m;N[t]++;D[t]+=t;}
 for(let u=0;12+16*u<=T;u++)for(let v=u;12+8*(u+v)<=T;v++){
  const t=12+8*(u+v);N[t]++;D[t]+=u===v?t/2:t;
 }
 for(let t=0;t<=T;t++){
  const pure=Number(t>=8&&t%8===0),single=Number(t>=6&&(t-6)%8===0);
  const dbl=t>=12&&(t-12)%8===0?1+Math.floor((t-12)/16):0;
  const eq=Number(t>=12&&(t-12)%16===0);
  if(N[t]!==pure+single+dbl||D[t]!==8*pure+t*(single+dbl)-t*eq/2)throw Error('length coefficient');
 }
 return {coefficients:T+1,catalogueRows:N.reduce((a,b)=>a+b,0)};
}
function main(){return {signs:signs(),halves:halfTests(),calibratedRationalSeries:series()};}
if(require.main===module)console.log(JSON.stringify(main()));
module.exports={boundedSign,main};
