"use strict";
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function q(a,b=1n){const z=gcd(a,b);return {a:a/z,b:b/z};}
function add(x,y){return q(x.a*y.b+y.a*x.b,x.b*y.b);}
function mul(x,y){return q(x.a*y.a,x.b*y.b);}
function up(x,s=1000000000n){return Number((x.a*s+x.b-1n)/x.b)/Number(s);}
function less(x,a,b){if(x.a*b>=a*x.b)throw Error("failed target "+a+"/"+b);}
function sum(N,d){
 const n=BigInt(N),m=BigInt(d),C=[q(1n)];let A=q(1n),f=1n,h=q(1n);
 if(m*m>n)throw Error("n lower bound");
 for(let k=1n;k<=40n;k++){
  let t=q(0n);for(let j=2n;j<=k;j++)t=add(t,mul(q(1n,m**(j-2n)),C[Number(k-j)]));
  const c=mul(q(3n,5n*k),t);C.push(c);A=mul(A,q(n,n-k+1n));f*=k;
  if(k%2n===0n)h=add(h,mul(mul(A,q(f)),mul(c,c)));
 }
 return h;
}
const tail=q(2450n*2n**41n,3n**41n);less(tail,148n,1000000n);
const rows=[];
for(const [n,d,b] of [[225,15,1275],[1024,32,1253],[131072,362,1251],[425000,651,1251]]){
 const low=sum(n,d),whole=add(low,tail);less(whole,BigInt(b),1000n);
 rows.push({minimumOrder:n,radicalDenominator:d,partialUpper:up(low),tailUpper:up(tail),totalUpper:up(whole)});
}
console.log(JSON.stringify({degreeCut:40,traceSquareBound:"9/25",rows},null,2));
