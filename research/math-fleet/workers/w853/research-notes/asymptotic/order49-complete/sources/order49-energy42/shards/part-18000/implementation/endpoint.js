'use strict';
const U=1000000000000n,NOM=100000000n,DEN=100000001n;
function factor(f,initial) {
 const n=f.length;let a=initial.slice();
 for(let h=0;h<75;h++){const b=Array(n);let drift=0;for(let i=0;i<n;i++){let sum=0;for(let j=0;j<n;j++)sum+=f[Math.abs(i-j)]*a[j];b[i]=Math.sqrt(n*n*a[i]/sum);drift=Math.max(drift,Math.abs(b[i]-a[i]));}a=b;if(drift<3e-15)break;}
 const quant=a.map((v,i)=>Math.round(Number(U)*(v+a[n-i-1])/2));if(quant.some(x=>!Number.isSafeInteger(x)||x<Number(U)))throw Error('positive endpoint scaling below one');
 const c=quant.map(BigInt),cs=c.map(x=>x*x),ord=BigInt(n),D=U*U*ord*ord,D2=D*D;
 const sqF=f.map(v=>BigInt(v*v));let sumSq=0n,peakRow=0n,peak=0n,maxErr=0n;
 for(let i=0;2*i<n;i++){let sum=0,z=0n;for(let j=0;j<n;j++){const d=Math.abs(i-j);sum+=quant[j]*f[d];z+=cs[j]*sqF[d];const t=c[i]*c[j]*BigInt(f[d]);if(t>peak)peak=t;}
  if(!Number.isSafeInteger(sum))throw Error('sum is outside integer arithmetic');const residual=c[i]*BigInt(sum)-D,err=residual<0n?-residual:residual;if(err>maxErr)maxErr=err;
  z*=cs[i];if(z>peakRow)peakRow=z;sumSq+=(i*2===n-1?1n:2n)*z;
 }
 if(maxErr*50000000000n>D||n!==49)throw Error('raw residual or scale-contraction scope');
 let prod=1n;for(const x of c)prod*=x;
 const lower=(a,b)=>a<0n?-((-a+b-1n)/b):a/b,up=(a,b)=>-lower(-a,b);
 const of=x=>{const y=Number(x);if(!Number.isSafeInteger(y)||BigInt(y)!==x)throw Error('packed endpoint range');return y;};
 return {quant,n,product:prod,Flo:of(lower(U*sumSq*NOM**4n,D2*DEN**4n)-U),Fhi:of(up(U*sumSq*DEN**4n,D2*NOM**4n)-U),
  rowHi:of(up(U*ord*peakRow*DEN**4n,D2*NOM**4n)-U),maxEntry:of(up(U*ord*peak*DEN**2n,D*NOM**2n)),error:of(up(U*maxErr,D))};
}
function all(words,initial){
 const n=49,id=Array.from({length:n},(_,i)=>i),natural=factor(id,initial),r=Number(4n*BigInt(n)),numer=U*natural.product**2n*NOM**BigInt(r),den=DEN**BigInt(r);
 return words.map(w=>{const f=id.slice();for(let i=0;i<w.length;i+=2)f[w[i]]=w[i+1];const x=factor(f,initial),cap=Number(numer/(den*x.product*x.product));if(!Number.isSafeInteger(cap))throw Error('unsafe capacity lower');return [cap,x.Flo,x.Fhi,x.rowHi,x.maxEntry,x.error];});
}
function bounds(values,ids){const min=[true,true,false,false,false,false];const z=values[ids[0]].slice();for(const i of ids)for(let j=0;j<z.length;j++)z[j]=min[j]?Math.min(z[j],values[i][j]):Math.max(z[j],values[i][j]);return z;}
module.exports={factor,all,bounds};