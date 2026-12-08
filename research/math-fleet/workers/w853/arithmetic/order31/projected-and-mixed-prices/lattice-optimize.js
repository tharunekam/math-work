"use strict";
module.exports = (function optimizedLattice(){
 const gcd=(x,y)=>y===0n?x:gcd(y,x%y);
 function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(d===0n)throw Error('zero denominator');if(d<0n){n=-n;d=-d;}const g=gcd(n<0n?-n:n,d);return[n/g,d/g];}
 const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>mul(a,rat(b[1],b[0])),pow=(a,i)=>i<0?pow(rat(a[1],a[0]),-i):rat(a[0]**BigInt(i),a[1]**BigInt(i)),Z=rat(0),one=rat(1);
 const floor=a=>a[0]<0n?-((-a[0]+a[1]-1n)/a[1]):a[0]/a[1],out=a=>a.map(String);
 function optimize(y,mx,E){const Y=rat(...y),[ei,ej,fi,fj,ij,tj]=E.map(q=>rat(...q)),moms=[one,ej,add(fj,ej),add(add(tj,mul(rat(3),fj)),ej)];
 if(sub(Y,one)[0]<=0n||ei[0]<0n||mx<3)throw Error('moment parameters');let slope=Z,m=null;
 if(ei[0]>0n){const z=div(sub(div(fi,rat(2)),ij),ei);m=Number(floor(z));if(!Number.isSafeInteger(m))throw Error('index');const f=sub(z,rat(m)),sec=add(mul(sub(one,f),pow(Y,m)),mul(f,pow(Y,m+1)));slope=mul(mul(sub(Y,one),ei),sec);}
 let best=null,bp=null;for(let p=0;p+1<=mx;p++)for(let q=p+2;q+1<=mx;q++){
 const nd=[p,p+1,q,q+1];let v=Z;for(const t of nd){let poly=[1n],den=1n;for(const s of nd)if(s!==t){let h=Array(poly.length+1).fill(0n);for(let k=0;k<poly.length;k++){h[k]-=BigInt(s)*poly[k];h[k+1]+=poly[k];}poly=h;den*=BigInt(t-s);}
 let em=Z;poly.forEach((c,k)=>{em=add(em,mul(rat(c),moms[k]));});v=add(v,div(mul(pow(Y,-t),em),rat(den)));}
 if(!best||sub(v,best)[0]>0n){best=v;bp=nd;}}
 return{secant:m,negativeNodes:bp,secantGain:out(slope),pureLower:out(best),lower:out(add(slope,best))};}
 return{optimize};})();
