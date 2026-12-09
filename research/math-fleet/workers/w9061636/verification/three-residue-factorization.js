'use strict';
// F9 = F3[w]/(w^2 + w - 1), encoded by a+3b for a+bw.
const m=x=>((x%3)+3)%3;
const enc=(a,b)=>m(a)+3*m(b);
const dec=x=>[x%3,Math.floor(x/3)];
const add=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a+c,b+d);};
const neg=x=>{let[a,b]=dec(x);return enc(-a,-b);};
const mul=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a*c+b*d,a*d+b*c-b*d);};
const pow=(x,n)=>Array.from({length:n}).reduce(z=>mul(z,x),1);
const sub=(x,y)=>add(x,neg(y)),w=3;
let values=0,models=0;
for(const e of [1,2])for(let y=0;y<9;y++){
 const r=mul(e,w),s=neg(mul(e,add(1,w))),roots=[];
 if(r===s||pow(r,3)!==s||pow(s,3)!==r||pow(sub(r,s),2)!==2)throw Error('centres');
 for(let u=0;u<9;u++){
  const F=add(add(pow(u,6),mul(e,pow(u,3))),2);
  const Q=sub(add(pow(u,2),mul(e,u)),1);
  if(F!==pow(Q,3)||F!==mul(pow(sub(u,r),3),pow(sub(u,s),3)))throw Error('factor');
  if(F===0)roots.push(u);
  values++;
 }
 if(roots.length!==2||!roots.includes(r)||!roots.includes(s))throw Error('multiplicity');
 models++;
}
console.log(JSON.stringify({field:'F3[w]/(w^2+w-1)',reducedSextics:models,evaluations:values,distinctCentres:2,cubicMultiplicities:[3,3],frobenius:'two-cycle'}));
