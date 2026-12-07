'use strict';
const C=x=>x*(x-1)/2;
function check(n,t,ds){const N=n-1,u=ds.map(d=>d-t),eps=u.map(C),U=u.reduce((a,b)=>a+b,0),k=eps.reduce((a,b)=>a+b,0);for(let i=0;i<n;i++)for(let X=0;X<1<<n;X++){if(X>>i&1)continue;let a=0,r=0;for(let j=0;j<n;j++)if(X>>j&1){a++;r+=u[j];}const b=N-a-ds[i];if(b<0)continue;const v=C(N)-C(ds[i])-(t-1)*a-r;
 if(2*r<U-u[i]-(N-a)-k+eps[i]||2*v+3*eps[i]>(N-t)**2+N-U+k+(2*t-1)*b)throw Error('partition');}}
let controls=0;for(let n=3;n<=5;n++){const d=Array(n).fill(0);function rec(i){if(i===n){for(let t=-1;t<=n;t++){check(n,t,d);controls++;}return;}for(d[i]=0;d[i]<n;d[i]++)rec(i+1);}rec(0);}
const table=[[574,125],[574,124],[574,123],[573,126],[573,125]].map(([E,A])=>{const U=A-114,H=969-E-285-6*U,k=H-(E-536),p=E-484,high=Math.floor((294-12*U+k)/2),b=Math.ceil((2*p-162+U-k)/11);if(E===573&&high>=E-486)throw Error('high stratum');return {E,A,k,minimumOrdinaryDegree:p,minimumBlankDegree:b,conditionalHigh:high};});
console.log(JSON.stringify({controls,table},null,2));
