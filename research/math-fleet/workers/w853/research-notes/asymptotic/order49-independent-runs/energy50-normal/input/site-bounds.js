'use strict';
function sites(c,L,graph,D) {
 const n=c.length,N=BigInt(n),Q=10n**12n,den=N*N*Q*Q,unit=10n**9n,abs=x=>x<0n?-x:x;
 const floor=(a,b)=>a/b-(a%b<0n?1n:0n),ceil=(a,b)=>-floor(-a,b);
 if(n!==49||c.some(v=>v<=0n||v>=3n*Q)||!Number.isSafeInteger(D)||D<0||D>10000000)throw Error('calibrated inputs');
 const callbacks=[];for(let i=0;i<25;i++){for(const mode of [0,1,2])callbacks.push((d,k)=>{let val=0n;for(const j of [i+d,i-d])if(j>=0&&j<n){const z=c[i]*c[j],x=z*BigInt(k)-den/N;val+=mode===2?x*x:z*BigInt(k-d)*(mode===0?1n:-1n);}return ceil(val*unit,mode===2?den**2n:den);});}
 for(const sign of [-1n,1n])callbacks.push((d,k)=>{let val=0n;for(let i=0;i+d<n;i++)val+=2n*c[i]*c[i+d]*BigInt(k-d);return ceil(sign*val*unit,den);});
 const vals=graph.maximize(n,L,callbacks).best, sqrtUp=t=>{let lo=0n,hi=1n;while(hi*hi<t)hi*=2n;while(hi-lo>1n){const m=(lo+hi)/2n;if(m*m>=t)hi=m;else lo=m;}return t===0n?0n:hi;},mul=(x,y)=>ceil(x*y,unit),max=(a,b)=>a>b?a:b;
 const x=sqrtUp(BigInt(D)*unit),Dcap=max(vals.at(-1),vals.at(-2))+10n;
 const row=Array.from({length:25},(_,i)=>{const upper=vals[3*i]+10n,minus=vals[3*i+1]+10n;return {upper,minus,c:max(upper,minus),spread:sqrtUp(vals[3*i+2]*unit+ceil(unit*unit,N**2n))+10n};});
 const all=[...row,...row.slice(0,-1).reverse()],rn=sqrtUp(all.reduce((t,w)=>t+w.c*w.c,0n)),rmax=unit+all.reduce((v,w)=>max(v,w.upper),0n);
 const beta=ceil(Dcap+2n*mul(rn,x)+mul(rmax,BigInt(D)),2n*N);
 return row.map(w=>{const dev=beta+mul(w.spread,x),up=unit+w.upper+dev,dn=unit-w.minus-dev;if(dn<=0n)throw Error('site denominator');return [Number(1000000n*unit/up),Number(ceil(1000000n*unit,dn))];});
}
module.exports={sites};