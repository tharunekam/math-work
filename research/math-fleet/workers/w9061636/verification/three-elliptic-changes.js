'use strict';
// Enumerate every admissible variable change over F9 and compare the five
// transformed Weierstrass coefficients, using the official mathlib convention.
const m=x=>((x%3)+3)%3;
const enc=(a,b)=>m(a)+3*m(b),dec=x=>[x%3,Math.floor(x/3)];
const add=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a+c,b+d);};
const neg=x=>{let[a,b]=dec(x);return enc(-a,-b);},sub=(x,y)=>add(x,neg(y));
const mul=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a*c+b*d,a*d+b*c-b*d);};
const pow=(x,n)=>Array.from({length:n}).reduce(v=>mul(v,x),1);
const group=[],orders={};let total=0;
for(let u=1;u<9;u++)for(let r=0;r<9;r++)for(let s=0;s<9;s++)for(let t=0;t<9;t++){
 const v=pow(u,7),twice=x=>mul(2,x);
 const a=[mul(v,twice(s)),mul(pow(v,2),neg(pow(s,2))),mul(pow(v,3),twice(t)),
 mul(pow(v,4),sub(2,twice(mul(s,t)))),mul(pow(v,6),sub(sub(pow(r,3),r),pow(t,2)))];
 const fixed=a.join(',')==='0,0,0,2,0';
 const classified=s===0&&t===0&&pow(u,4)===1&&pow(r,3)===r;
 if(fixed!==classified)throw Error('coordinate classification mismatch');
 if(fixed)group.push([u,r]);
 total++;
}
const law=([u,r],[v,s])=>[mul(u,v),add(mul(r,pow(v,2)),s)];
const key=a=>a.join(','),known=new Set(group.map(key));
for(const a of group){
 for(const b of group)if(!known.has(key(law(a,b))))throw Error('closure');
 let p=[1,0],n=0;do{p=law(p,a);n++;}while(key(p)!=='1,0'&&n<=12);
 orders[n]=(orders[n]||0)+1;
}
if(group.length!==12||JSON.stringify(orders)!=='{"1":1,"2":1,"3":2,"4":6,"6":2}')throw Error('orders');
console.log(JSON.stringify({field:'F9',admissibleChanges:total,curve:'y^2=x^3-x',ellipticStabilizer:group.length,elementOrders:orders}));
