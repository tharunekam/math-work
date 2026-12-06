'use strict';
// Mixed complex Gaussian moments with up to four fixed coordinates.
function buildCosts({cut,n,f,c,non,statistics,op,inv,paired,q,mul,le,div,preciseRoot,add,power}) {
 const degree=Math.floor(cut/2), K=[],L=[], row=q(statistics.rowUpperUnits,1000);
 for(let j=0;j<=degree;j++) {
   K[j]=j===0?q(1):mul(row,power(op,2*j-1));
   L[j]=mul(row,power(op,2*j));
 }
 function polmul(x,y){const z=[];for(let i=0;i<=degree;i++){
   let sum=q(0);for(let j=0;j<=i;j++)sum=add(sum,mul(x[j]||q(0),y[i-j]||q(0)));z[i]=sum;
 }return z;}
 const K2=polmul(K,K),K3=polmul(K2,K),K4=polmul(K2,K2);
 const L2=polmul(L,L),L4=polmul(L2,L2),KL2=polmul(K,L2),K2L2=polmul(K2,L2);
 const moment=[null,K,[],[],[]];
 for(let m=0;m<=degree;m++){
   moment[2][m]=add(mul(2,K2[m]),L2[m-1]||q(0));
   moment[3][m]=add(mul(6,K3[m]),mul(9,KL2[m-1]||q(0)));
   moment[4][m]=add(mul(24,K4[m]),add(mul(72,K2L2[m-1]||q(0)),mul(9,L4[m-2]||q(0))));
 }
 const tagged=[c];
 for(let t=1;t<=4;t++){
   const norms=polmul(paired,moment[t]).map((x,m)=>t+2*m<=cut?
     preciseRoot(div(x,mul(power(n,t),f[2*m+t]))):q(0));
   tagged[t]=[];
   for(let k=t;k<=cut;k++){
     let upper=q(0);for(let m=0;2*m+t<=k;m++)upper=add(upper,mul(norms[m],non[k-2*m-t]));
     const naive=mul(power(inv,t),c[k-t]);tagged[t][k]=le(upper,naive)?upper:naive;
   }
 }
 return function cost(t,k){return t<=4?tagged[t][k]:mul(power(inv,t),c[k-t]);}
}
module.exports={buildCosts};
