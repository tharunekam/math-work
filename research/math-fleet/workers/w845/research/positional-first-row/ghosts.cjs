'use strict';
function ghostSearch(radix,degree,budget=0,limit=Infinity){
 const p=65521, A=new Int16Array(degree+1), C=new Int16Array(degree+1),ga=new Int32Array(degree+1),gc=new Int32Array(degree+1),pair=new Int16Array(degree+1),parity=new Uint8Array(degree+1);
 A[0]=C[0]=parity[0]=1;
 for(let w=1;w<=9;w++)for(let n=w;n<=degree;n++)parity[n]^=parity[n-w];
 for(let n=1;n<=degree;n++){let q=1;while(Math.floor(n/q)%radix===0)q*=radix;const d=(Math.floor(n/q)%radix)*q;pair[n]=n===d?0:d;}
 const levels=Array(degree+1).fill(0),positive=[];let visits=0,stopped=false;
 function go(n,remaining){
  if(++visits>limit){stopped=true;return}
  levels[n-1]++;if(!positive[n-1])positive[n-1]=[Array.from(A.slice(0,n)),Array.from(C.slice(0,n))];
  if(n>degree)return;
  const d=pair[n],sign=d?A[d]*A[n-d]:1;
  let u=0,v=0;for(let i=1;i<n;i++){u-=ga[i]*A[n-i];v-=gc[i]*C[n-i];}
  const rough=(n%2!==0&&n%3!==0&&n%5!==0&&n%7!==0);
  for(let h=0;h<(n===1||d&&remaining===0?1:2);h++){const s=h?-sign:sign;A[n]=s;ga[n]=(u+n*s)%p;
   for(let t=parity[n]?-1:0;t<=parity[n];t+=2){C[n]=t;gc[n]=(v+n*t)%p;if(rough&&(ga[n]-gc[n])%p!==0)continue;go(n+1,remaining-(h&&d?1:0));if(stopped)return;}
  }
 }
 go(1,budget);const last=levels.findIndex(x=>x===0);let best=last<0?degree:last-1;return {radix,degree,budget,p,complete:!stopped,visits,last:best,levels,witness:positive[best]};
}
module.exports = {ghostSearch};
