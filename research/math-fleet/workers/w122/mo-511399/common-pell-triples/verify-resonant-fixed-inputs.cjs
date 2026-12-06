'use strict';
// Exact polynomial equality and rational-collision classification from the two complete factor catalogs.
function fixedInputChecks(previous,higher) {
 const trim=a=>{while(a.length>1&&!a.at(-1))a.pop();return a},sc=(a,x)=>trim(a.map(y=>x*y));
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))),sub=(a,b)=>add(a,sc(b,-1n));
 const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)};
 const identities=[];for(let h=3;h<=101;h+=2){const v=BigInt(h),H=v*v,B=(H-1n)/2n,G=v*(H-1n),den=2n*H*B*B,ab=sc([H-B*B,H+B*B],G),step=[-2n,0n,4n];let V=[0n],U=sub(ab,[0n,2n*den]),Rm=[0n],R=[1n];
 for(let j=0;j<(h-1)/2;j++){[V,U]=[U,add(sub(mul(step,U),V),sc(ab,2n))];[Rm,R]=[R,sub(mul([0n,2n],R),Rm)]}
 let twiceNw=sub(add(U,V),ab);if(twiceNw[0])throw Error('not divisible by N');const c=add(add(U,V),twiceNw.slice(1)),D=den*G,X=sub(sc(R,B-v),sc(Rm,B+v));
 const lhs=sc(add([D],sc(c,H)),2n*B*B),rhs=sc(mul([1n,1n],mul(X,X)),D);
 if(String(lhs)!==String(rhs)||c.length!==h+1||X.reduce((a,b)=>a+b,0n)!==B-H)throw Error('Chebyshev identity '+h);identities.push(h);}
 const factors=[];for(let z of [...previous.rows,...higher.rows]){
 let h=BigInt(z.h),H=h*h,B=(H-1n)/2n,found=[];
 z.horizontalFactors.forEach((ss,j)=>{let a=ss.map(BigInt),[i,k]=z.pairs[j];if(i!==0||k!==1||a.length>3)return;
 let w,d;if(a.length===2){w=a[0]**2n;d=a[1]**2n;}else{if(a.length!==3||a[1])return;w=-a[0];d=a[2];}
 const num=d*H*H,den=d*(B+1n)**2n-w;if(den>0n&&num%den===0n)found.push([j,String(num/den)]);});
 if(found.length!==2||found.some(([_,m])=>m!==String(H)))throw Error('unexpected integral collision');
 factors.push([z.h,...found.map(([i,m])=>[i,Number(m)])]);}
 return {chebyshevIdentityHeights:identities,integralCollisionsOverRationalSquaredParameter:factors,h3:'R(n)=(2n-7)/4; the two roots of R²−1 are 3/2 and 11/2',generalIntegerGenus:['h+1','h-1'],rationalInputMinimumGenus:3};
}
const base=require('./resonant-generic-groups.json');
const extra=require('./resonant-groups-through-51.json');
console.log(JSON.stringify(fixedInputChecks(base,extra),null,2));
