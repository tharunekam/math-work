'use strict';
// Exact expansion in Z[d] with d²=3 and exhaustive reduction in F9.
const A=(a,b)=>[a[0]+b[0],a[1]+b[1]],N=n=>[BigInt(n),0n],D=[0n,1n];
const M=(a,b)=>[a[0]*b[0]+3n*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const P=(a,n)=>Array.from({length:n}).reduce(v=>M(v,a),N(1));
const mon=(n,...xs)=>xs.reduce(M,N(n)),sum=(...xs)=>xs.reduce(A,N(0)),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const F=(x,y,c)=>sum(P(c,6),mon(10,x,P(c,3)),mon(12,y,c),mon(5,P(x,2)));
let lifted=0;
for(let X=-4;X<=4;X++)for(let Y=-3;Y<=3;Y++)for(let C=-4;C<=4;C++)for(let W=-3;W<=3;W++){
 let x=N(X),y=N(Y),c=[BigInt(C),BigInt(Y)],w=[BigInt(W),BigInt(X)];
 let chart=sum(mon(1,P(D,3),P(w,6)),mon(6,c,P(D,2),P(w,5)),mon(15,P(c,2),D,P(w,4)),M(sum(mon(20,P(c,3)),mon(10,x)),P(w,3)),mon(1,D,sum(mon(5,P(c,4)),mon(10,x,c)),P(w,2)),M(sum(mon(2,P(c,5)),mon(10,x,P(c,2)),mon(4,y)),w));
 if(!eq(F(x,y,A(c,M(D,w))),A(F(x,y,c),M(P(D,3),chart))))throw Error('integral chart identity');
 lifted++;
}
const m=x=>((x%3)+3)%3,enc=(a,b)=>m(a)+3*m(b),dec=x=>[x%3,Math.floor(x/3)];
const add=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a+c,b+d);},neg=x=>{let[a,b]=dec(x);return enc(-a,-b);},sub=(x,y)=>add(x,neg(y));
const mul=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a*c+b*d,a*d+b*c-b*d);},pow=(x,n)=>Array.from({length:n}).reduce(v=>mul(v,x),1);
let fibres=0,pairs=0;
for(const e of [1,2])for(let c=0;c<9;c++)for(let y=0;y<3;y++){
 if(add(pow(c,2),mul(e,c))!==1||add(e,y)===0)continue;
 const L=add(mul(2,pow(c,3)),e),R=add(add(mul(2,pow(c,5)),mul(e,pow(c,2))),y);
 if(L!==sub(c,e)||R!==add(e,y)||!L||!R)throw Error('singular fibre');
 const a=mul(L,R);if(!neg(pow(a,3)))throw Error('zero discriminant');
 for(let w=0;w<9;w++)for(let v=0;v<9;v++){
   const curve=pow(v,2)===add(mul(L,pow(w,3)),mul(R,w));
   let W=mul(L,w),V=mul(L,v);
   if(curve!==(pow(V,2)===add(pow(W,3),mul(a,W))))throw Error('coordinate map');
   pairs++;
 }
 fibres++;
}
console.log(JSON.stringify({integralQuadraticIdentities:lifted,actualReducedEllipticCharts:fibres,exhaustiveF9CoordinatePairs:pairs,jInvariant:0}));
