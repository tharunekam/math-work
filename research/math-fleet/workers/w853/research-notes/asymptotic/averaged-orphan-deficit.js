"use strict";
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);const d=gcd(a,b);return[a/d,b/d];}
const zero=Q(0),one=Q(1);
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>Q(-a[0],a[1]);
const sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const sq=a=>mul(a,a),sum=a=>a.reduce(add,zero),pos=a=>a[0]>0n?a:zero;
function test(){
 let tested=0,worst=zero,at=null;
 for(let k=0;k<=20;k++)for(let l=0;k+l<=20;l++)for(let m=0;k+l+m<=20;m++){
  const u=[k,l,m].map(x=>Q(x,40)),center=Q(40-2*(k+l+m),40);
  if(center[0]===center[1])continue;
  const r=x=>div(x,sub(one,x)),Z=add(div(center,sub(one,center)),mul(Q(2),sum(u.map(r))));
  const lost=sum(u.map(x=>pos(add(sub(div(mul(Q(2),r(x)),Z),mul(Q(2),x)),sq(x)))));
  if(sub(lost,Q(1,4))[0]>0n)throw Error("quarter bound");
  if(sub(lost,worst)[0]>0n){worst=lost;at=[k,l,m,Number(center[0]*40n/center[1])];}
  tested++;
 }
 if(sub(worst,Q(1,4))[0]!==0n)throw Error("missing sharp example");
 return {tested,denominator:40,worst:worst.join("/"),maximizer:at};
}
module.exports={test};if(require.main===module)console.log(JSON.stringify(test(),null,2));
