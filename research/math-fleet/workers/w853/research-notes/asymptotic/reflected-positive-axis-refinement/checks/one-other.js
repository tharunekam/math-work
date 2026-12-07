'use strict';
function oneOther(N,lowQ,highQ,otherOpQ,negOpQ,evenOpQ,rowQ,W) {
 function choose(n,k){let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n-i+1)/BigInt(i);return r;}
 function fact(n){let r=1n;for(let i=2;i<=n;i++)r*=BigInt(i);return r;}
 function ceiling(x,y){if(x<0n||y<=0n)throw Error('invalid nonnegative rounding');return (x+y-1n)/y;}
 function minimum(a,b){return a[0]*b[1]<=b[0]*a[1]?a:b;}
 const n=BigInt(N),m=BigInt(Math.floor(N/2)),[l,ld]=lowQ,[h,hd]=highQ,[rs,rd]=rowQ,ans=Array(N+1).fill(null);
 if(l<=0n)return ans;
 let c=rs*ld*ld,d=rd*n*l*l;
 if(2n*m*c<d){c=1n;d=2n*m;}if(2n*c>d){c=1n;d=2n;}
 for(let k=3;k<=N;k++){
  const j=Math.floor(k/2),b=BigInt(k-1),odd=k%2===1;
  const [op,opd]=minimum(otherOpQ,odd?evenOpQ:negOpQ);
  const t=odd?j-1:j-2,d0=2n**BigInt(t)*fact(t);
  const varNum=odd?c*n-d:c*c,varDen=odd?d*n:4n*d*d;
  if(varNum<0n||varDen<=0n)throw Error('invalid projection variance');
  ans[k]=ceiling(W*n**BigInt(k)*h**b*op*varNum,BigInt(k)*choose(N,k)*hd**b*opd*varDen*d0*d0);
 }
 return ans;
}
module.exports={oneOther};
