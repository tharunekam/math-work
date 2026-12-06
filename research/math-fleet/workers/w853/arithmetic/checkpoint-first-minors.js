'use strict';
// Dense scalar layers for the rank-two open-slot transfer. At an even cut the
// balanced suffix is invariant under exchanging the colors of rows and columns.
function allFirstMinors(n) {
 if(!Number.isInteger(n)||n<1)throw Error('positive matrix order required');
 const B=Array.from({length:n+3},(_,i)=>BigInt(i)),mid=Math.floor(n/2);
 const even=[],tri=[],odd=[],neg=[];
 for(let r=0,e=0,t=0,o=0,m=0;r<=n+2;r++){
  even.push(e);tri.push(t);odd.push(o);neg.push(m);
  e+=(r+1)**2;t+=(r+1)*(r+2)/2;o+=r*(r+1);m+=(r+1)*(r+2);
 }
 const sym=(r,a,b)=>tri[r]+(a>=b ? a*(a+1)/2+b : b*(b+1)/2+a);
 // After a row at i the excess of row stubs is one. Its suffix will only
 // be needed for the preceding even cut, so discard it after folding.
 const suffix=Array(n+1),stride=7;suffix[n]=[1n];
 function previous(i,s){
  const e=Math.min(i,n-i),o=Math.min(i+1,n-i),em=Math.min(i+1,n-i-1),x=BigInt(i-mid);
  const half=new Array(odd[o+1]).fill(0n);
  for(let r=1;r<=o;r++)for(let a=0;a<=r;a++)for(let b=0;b<r;b++){
   let z=0n;
   if(r<=em)z=s[sym(r,a,b+1)]-x*s[sym(r,a,b)];
   if(a)z+=B[a]*x*s[sym(r-1,a-1,b)];
   if(r>a)z+=B[r-a]*s[sym(r-1,a,b)];
   half[odd[r]+a*r+b]=z;
  }
  const t=new Array(tri[e+1]);
  for(let r=0;r<=e;r++)for(let a=0;a<=r;a++)for(let b=0;b<=a;b++){
   const base=odd[r+1]+a*(r+1)+b,old=odd[r]+a*r+b;
   let z=r+1<=o?half[base+r+1]-x*half[base]:0n;
   if(b)z+=B[b]*x*half[old-1];
   if(r>b)z+=B[r-b]*half[old];
   t[sym(r,a,b)]=z;
  }
  return t;
 }
 let rolling=suffix[n];
 for(let i=n-1;i>=0;i--){rolling=previous(i,rolling);if(i%stride===0)suffix[i]=rolling;}
 let cacheStart=-1,cache=[];
 function layer(j){
  if(suffix[j])return suffix[j];
  const start=j-j%stride;
  if(start!==cacheStart){
   cacheStart=start;cache=[];const end=Math.min(n,start+stride);let v=suffix[end];
   for(let t=end-1;t>start;t--){v=previous(t,v);cache[t-start]=v;}
  }
  return cache[j-start];
 }
 // Row update and column update share one rule after interchanging the two
 // coordinates. A stage stores r row stubs, c=r−balance column stubs.
 function step(st,max,nextMax,x,row,balance) {
  const b2=balance+(row?1:-1), prev=balance===0?even:balance===1?odd:neg,
        next=b2===0?even:b2===1?odd:neg;
  const out=new Array(next[nextMax+1]).fill(0n);
  for(let r=Math.max(0,balance);r<=max;r++){
   const c=r-balance,cc=r-b2;
   for(let a=0;a<=r;a++)for(let b=0;b<=c;b++){
    const z=st[prev[r]+a*(c+1)+b];if(!z)continue;
    if(row) {
     if(r+1<=nextMax){
      const u=next[r+1]+a*(c+1)+b;out[u+c+1]+=z;out[u]-=x*z;
     }
     if(r<=nextMax){
      const u=next[r]+a*(cc+1)+b;
      if(b)out[u-1]+=B[b]*x*z;if(c>b)out[u]+=B[c-b]*z;
     }
    }else{
     if(r<=nextMax){
      const u=next[r]+a*(cc+1)+b;out[u+1]+=z;out[u]-=x*z;
     }
     if(r && r-1<=nextMax){
      const u=next[r-1]+a*(c+1)+b;
      if(a)out[u-c-1]+=B[a]*x*z;if(r>a)out[u]+=B[r-a]*z;
     }
    }
   }
  }
  return out;
 }
 const P=suffix[0][0],C=Array.from({length:n},()=>Array(n));
 let pref=[1n],pm=0;
 for(let i=0;i<=Math.floor((n-1)/2);i++){
  let v=pref,vm=pm;
  for(let j=i;j<n-i;j++){
   // The omitted row and omitted column have now both been passed.
   const rm=Math.min(vm,n-j-1),s=layer(j+1);let sum=0n;
   for(let r=0;r<=rm;r++)for(let a=0;a<=r;a++){
    sum+=v[even[r]+a*(r+1)+a]*s[sym(r,a,a)];
    for(let b=0;b<a;b++)sum+=(v[even[r]+a*(r+1)+b]+v[even[r]+b*(r+1)+a])*s[sym(r,a,b)];
   }
   C[i][j]=sum;C[j][i]=sum;C[n-1-i][n-1-j]=sum;C[n-1-j][n-1-i]=sum;
   if(j+1<n-i){
    const cm=Math.min(vm,n-j-2),nn=Math.min(vm+1,n-j-1);
    const tmp=step(v,vm,cm,BigInt(j-mid),false,0);
    v=step(tmp,cm,nn,BigInt(j+1-mid),true,-1);vm=nn;
   }
  }
  if(i<Math.floor((n-1)/2)){
   const cm=Math.min(i+1,n-i),nn=Math.min(i+1,n-i-1);
   pref=step(step(pref,pm,cm,BigInt(i-mid),true,0),cm,nn,BigInt(i-mid),false,1);pm=nn;
  }
 }
 for(let i=0;i<n;i++){let check=0n;for(let j=0;j<n;j++)check+=B[Math.abs(i-j)]*C[i][j];if(P!==check)throw Error('row Laplace '+n+','+i);}
 return {P,C};
}
module.exports={allFirstMinors};
