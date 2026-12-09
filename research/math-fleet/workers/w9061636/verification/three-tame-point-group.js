'use strict';
const m=x=>((x%3)+3)%3,enc=(a,b)=>m(a)+3*m(b),dec=x=>[x%3,Math.floor(x/3)];
const A=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a+c,b+d);},N=x=>{let[a,b]=dec(x);return enc(-a,-b);},M=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a*c+b*d,a*d+b*c-b*d);};
const P=(x,n)=>Array.from({length:n}).reduce(v=>M(v,x),1);
const eq=(p,q)=>!p||!q?p===q:p[0]===q[0]&&p[1]===q[1];
let actions=0,checks=0,nonTwoFixed=0;
for(let a=1;a<9;a++)for(let u=1;u<9;u++)for(let b=0;b<9;b++){
 if(P(u,2)!==2||A(P(b,3),M(a,b))!==0)continue;
 const fn=p=>p===null?null:[A(M(P(u,2),p[0]),b),M(P(u,3),p[1])];
 const points=[null];
 for(let x=0;x<9;x++)for(let y=0;y<9;y++)if(P(y,2)===A(P(x,3),M(a,x)))points.push([x,y]);
 for(const p of points){let q=fn(p);if(!points.some(r=>eq(r,q)))throw Error('off curve');if(!eq(fn(q),p===null?null:[p[0],N(p[1])]))throw Error('square unequal');if(eq(q,p)&&p!==null&&p[1]!==0)nonTwoFixed++;checks++;}
 actions++;
}
if(nonTwoFixed)throw Error('non-2-torsion fixed');
console.log(JSON.stringify({field:'F9',quarticActions:actions,actualEllipticPointChecks:checks,fixedOutsideTwoTorsion:nonTwoFixed}));
