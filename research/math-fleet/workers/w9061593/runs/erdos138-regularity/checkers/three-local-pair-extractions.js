"use strict";
function run() {
 const mod=(x,p)=>(x%p+p)%p;let windows=0,wrapped=0,shifted=0;
 for(const p of [101,127,149])for(const N of [13,17,23])for(let l=2;l<=6;l++)for(let q=1;q*l<=N/2;q++)for(let a=0;a<p;a++){
  const row=Array.from({length:l},(_,i)=>mod(a+q*i,p)),marks=row.filter((u,j)=>u<N&&(u+2*j)%5!==3);if(!marks.length)continue;
  windows++;if(row.some((v,i)=>i&&v<row[i-1]))wrapped++;
  const r=mod(marks[0],q);if(marks.some(v=>mod(v,q)!==r))throw Error('marks split over wrap');
  const lo=Math.min(...marks.map(x=>(x-r)/q)),hi=Math.max(...marks.map(x=>(x-r)/q)),M=Math.floor((N-1-r)/q)+1,s=Math.min(lo,M-l);
  if(s<0||hi>=s+l||s>lo||s+l>M)throw Error('ordinary fitting failed');if(r+q*s!==a)shifted++;}
 let N=64,pts=[];for(let i=0;i<N;i++)for(let j=0;j<N;j++)for(let k=0;k<N;k++)if(mod(i*i+3*j+5*k+i*j*k,11)>2)pts.push([i,j,k]);
 function windows3(n,q,r,l){const len=Math.floor((n-1-r)/q)+1,out=[];let j=0;while(len-j>=2*l){out.push(Array.from({length:l},(_,i)=>r+(j+i)*q));j+=l;}const t=Array.from({length:len-j},(_,i)=>r+(j+i)*q);if(t.length<l)throw Error('third axis short');out.push(t.slice(0,l));if(t.length>l)out.push(t.slice(-l));return out;}
 const stages=[],axes=[[0,2,1],[1,2,0],[0,1,2]],widths=[20,8,4],steps=[2,2,1];
 let origin=[0,0,0],step=1;
 for(let g=0;g<3;g++){const [i,j,k]=axes[g],l=widths[g],q=steps[g],cnt=new Map();for(const u of pts){const key=u[i]*N+u[j];cnt.set(key,(cnt.get(key)||0)+1);}
  const d=pts.length/N**3;let best=null;
  for(let a=0;a+q*(l-1)<N;a+=Math.max(1,Math.floor(l/4)))for(let b=0;b+q*(l-1)<N;b+=Math.max(1,Math.floor(l/4))){
   const T=new Set();for(let u=0;u<l;u++)for(let v=0;v<l;v++){const x=a+q*u,y=b+q*v,key=x*N+y;if((cnt.get(key)||0)>=d*N/2&&(x+3*y+g)%7)T.add(key);}
   if(!best||T.size>best.T.size)best={a,b,T};}
  const {a,b,T}=best,tau=T.size/l**2,pp=pts.filter(v=>T.has(v[i]*N+v[j]));if(pp.length+1e-6<d*tau*l*l*N/2)throw Error('projection');
  let win=[],start=0;for(let r=0;r<q;r++)for(const inds of windows3(N,q,r,l)){const set=new Set(inds),cur=pp.filter(x=>set.has(x[k]));if(cur.length>win.length){win=cur;start=inds[0];}}
  if(win.length/l**3+1e-7<d*tau/4)throw Error('third-axis transfer');const base=[0,0,0];base[i]=a;base[j]=b;base[k]=start;
  origin=origin.map((v,j)=>v+step*base[j]);step*=q;pts=win.map(v=>v.map((x,j)=>(x-base[j])/q));N=l;
  if(pts.some(t=>t.some(x=>!Number.isInteger(x)||x<0||x>=N)))throw Error('invalid physical change of index');
  stages.push({relativeInput:d,relativePairAgreement:tau,outputSites:pts.length,step});}
 const p=65537,E=(u,x,y)=>mod(u[0]+u[1]*x+u[2]*y+u[3]*x*y,p);let count=0;
 for(let a=1;a<=7;a++)for(let b=1;b<=5;b++){const z1=3,z2=9,den=z2-z1,A=[3,a,b,2],B=[b,8,5,a],C=[a+b,7,3*a,4*b],D=[b,2*a,5,7*b];
  const lo=[A[0]+B[0],A[1],B[1],0].map((u,i)=>den*u+z2*C[i]-z1*D[i]),hi=[A[2]+B[2],A[3],B[3],0].map((u,i)=>den*u+D[i]-C[i]);
  for(const P of pts){const [x,y,z]=P.map((v,j)=>origin[j]+step*v),left=den*(E(A,x,z)+E(B,y,z))+(z2-z)*E(C,x,y)+(z-z1)*E(D,x,y);
   if(mod(left-E(lo,x,y)-z*E(hi,x,y),p))throw Error('trilinear three-plane formula');count++;}}
 return {cyclicWindows:windows,wrapped,translatedWindows:shifted,stages,finalPhysicalOrigin:origin,finalPhysicalStep:step,finalExactAssemblies:count};
}
if(typeof module!=="undefined")console.log(JSON.stringify(run(),null,2));
