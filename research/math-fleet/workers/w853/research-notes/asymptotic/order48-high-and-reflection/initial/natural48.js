'use strict';
function calculate(n, core, spectra, integerScales){
 const scale=integerScales(n), N=BigInt(n), U=10n**12n;
 const f=Array.from({length:n},(_,i)=>i);
 const T=scale.map((v,i)=>scale.map((w,j)=>Number(v*w*BigInt(Math.abs(i-j)))/Number(N*N*U*U)));
 function trial(sign){
  const half=Math.floor(n/2),v=f.map((_,i)=>sign===-1?i-(n-1)/2:(i-(n-1)/2)**2);
  function projection(x){
    const y=x.map((v,i)=>(v+sign*x[n-1-i])/2);
    const mean=y.reduce((s,w)=>s+w,0)/n;
    const z=y.map(w=>w-mean),norm=Math.hypot(...z);
    return z.map(w=>w/norm);
  }
  let a=projection(v);
  for(let t=0;t<160;t++)a=projection(T.map(row=>-row.reduce((s,w,j)=>s+w*a[j],0)));
  const b=a.map(v=>BigInt(Math.round(1e12*v)));
  for(let i=0;i<half;i++)b[n-1-i]=BigInt(sign)*b[i];
  if(sign===1){const sum=b.reduce((x,y)=>x+y,0n);if(n%2)b[half]-=sum;else{if(sum%2n)throw Error('reflection correction');b[half-1]-=sum/2n;b[half]-=sum/2n;}}
  return b;
 }
 const u=trial(-1),w=trial(1),z=core.certify(n,f,scale,u,w);
 const axes=spectra.certifiedSpectrum({f,scale:scale.map(String)});
 if(axes.axes.reduce((s,x)=>s+x.brackets.length,0)!==n)throw Error('full spectrum cardinality');
 return {n,f,scale:scale.map(String),u:u.map(String),w:w.map(String),z,axes};
}
module.exports={calculate};
