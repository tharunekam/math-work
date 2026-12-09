import {readFileSync} from 'node:fs';
function audit(rows){
 const assert=(a,m)=>{if(!a)throw Error(m)};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
 const F=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]};
 const add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]),div=(a,b)=>mul(a,[b[1],b[0]]),pow=(a,n)=>F(a[0]**BigInt(n),a[1]**BigInt(n)),lt=(a,b)=>a[0]*b[1]<b[0]*a[1],min=(a,b)=>lt(a,b)?a:b;
 const scale=1n<<128n,ceil=(a,b)=>(a+b-1n)/b,up=a=>ceil(a[0]*scale,a[1]),upmul=(a,b)=>ceil(a*b,scale);
 function uppow(a,n){let b=up(a),v=scale;while(n){if(n%2)v=upmul(v,b);n=Math.floor(n/2);if(n)b=upmul(b,b)}return v}
 function binom(n,k){let v=1n;for(let i=1;i<=k;i++){let u=v*BigInt(n-i+1);assert(u%BigInt(i)===0n,"binomial exact");v=u/BigInt(i)}return v}
 const T=k=>k*(k-1)/2;
 const results=[];let checked=0,exact=0,oldGain=0;
 assert(JSON.stringify(rows.map(r=>r[0]))===JSON.stringify(Array.from({length:288},(_,i)=>74+i).filter(k=>k%2&&k%3)),"order domain");
 for(const [k,r0,a,b] of rows){
   let m0=T(k-1)+4,R=m0>=27591?60:m0>=14303?40:25,n=1;
   while(T(n)<R*m0-2)n++;
   const q=Math.floor(n/4),S=k+1,M=6*q+74;
   assert(q>=74&&T(n-1)<R*m0-2&&r0<=S&&a>0&&b>0,"q");
   const x=F(a,b),B6=sub(pow(add(F(1),x),6),F(1)),B7=sub(pow(add(F(1),x),7),F(1)),y=div(F(S,4*q-S),B6),z6=add(F(1),mul(y,B6)),z7=add(F(1),mul(y,B7));
   const mass=div(mul(F(6*q),mul(x,y)),pow(z7,2));
   const mass2=mul(mul(F(q),mul(x,y)),min(div(F(6),pow(z6,2)),add(div(F(6*(q-74),q),pow(z6,2)),div(F(7*74,q),pow(z7,2)))));
   assert(lt(F(0),y)&&!lt(F(1),y)&&!lt(mass2,mass),"mass");
   const conflict=mul(F(2*M,M-1),pow(F(30*q+888,M),2));
   const budget=sub(F(75),conflict);
   assert(lt(F(0),budget),"budget");
   const deriv=add(F(S),mul(F(2*q),pow(mul(y,B6),2)));
   const base=upmul(upmul(uppow(z6,4*(q-74)),uppow(z7,296)),uppow(div(F(1),y),S));
   function bound(r,V,factor,limit){
     checked++;
     if(r<1||!lt(deriv,F(18*r*q,M)))return false;
     const u=upmul(upmul(base,uppow(div(F(1),x),4*r)),up(div(factor,mul(F(4),pow(V,2)))));
     return u*limit[1]<scale*binom(M,r)**3n*limit[0];
   }
   function direct(r,V,factor,limit){
     const factors=[[z6,4*(q-74)],[z7,296],[div(F(1),y),S],[div(F(1),x),4*r],[div(factor,mul(F(4),pow(V,2))),1]];
     let L=limit[1],H=limit[0]*binom(M,r)**3n;
     for(const [v,e] of factors){L*=v[0]**BigInt(e);H*=v[1]**BigInt(e)}
     exact++;return L<H;
   }
   assert(bound(r0,mass,F(1),F(1))&&direct(r0,mass,F(1),F(1)),"old row "+k);
   let r=r0;
   assert(bound(r,mass2,F(121,196),budget),"new base "+k);
   while(r>1&&bound(r-1,mass2,F(121,196),budget))r--;
   assert(direct(r,mass2,F(121,196),budget),"exact new row "+k);
   const old=Math.min(T(k)-1,T(k+1)-2*(r0-1)+1),neu=Math.min(T(k)-1,T(k+1)-2*(r-1)+1);
   oldGain+=old-Math.min(T(k)-1,T(k+1)-2*Math.floor(3*k/4)+1);
   results.push({k,r0,r,a,b,q,gain:neu-old,conflictCeil:Number(ceil(conflict[0],conflict[1]))});
 }
 assert(rows.length===96&&oldGain===5618,"count");
 return {checked,exact,oldGain,improved:results.filter(x=>x.r<x.r0).length,gain:results.reduce((s,x)=>s+x.gain,0),minReduction:Math.min(...results.map(x=>x.r0-x.r)),maxReduction:Math.max(...results.map(x=>x.r0-x.r)),results};
}
console.log(JSON.stringify(audit(JSON.parse(readFileSync(new URL('orders.json',import.meta.url),'utf8'))),null,2));
