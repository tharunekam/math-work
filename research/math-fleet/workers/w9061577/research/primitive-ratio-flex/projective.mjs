#!/usr/bin/env node
const N=210768n;

function mod(x,p) { return (x%p+p)%p; }
function prime(p) {
  if(p<2)return false;
  for(let t=2;t*t<=p;t++)if(p%t===0)return false;
  return true;
}
function projective(u,v,p) {
  if(!prime(p)||p<5||p>499)throw Error("prime must be between 5 and 499");
  const P=BigInt(p),a=Number((u**3n+v**3n)%P),b=Number((u+v)%P),n=Number(N%P);
  let points=0,flexes=0;
  function check(x,y,z) {
    const F=a*x**3-y**3-b*x*z*z+y*z*z-n*z**3;
    if(mod(F,p)!==0)return;
    points++;
    const H=3*a*x*y*(b*x-y+3*n*z)-a*x*z*z+b*b*y*z*z;
    if(mod(H,p)===0)flexes++;
  }
  for(let x=0;x<p;x++)for(let y=0;y<p;y++)check(x,y,1);
  for(let y=0;y<p;y++)check(1,y,0);
  check(0,1,0);
  return {p,points,flexes,projectivePoints:p*p+p+1};
}
function first(u,v,cap=97) {
  for(let p=5;p<=cap;p++)if(prime(p)){
    const row=projective(u,v,p);
    if(row.flexes===0)return row;
  }
  return null;
}
function gcd(x,y){while(y)[x,y]=[y,x%y];return x;}
if(process.argv[2]==="--audit") {
  let tested=0,maxPrime=0;
  const counts={};
  for(let v=1;v<=101;v+=2)for(let u=1;u<=v;u+=2)if(gcd(u,v)===1) {
    const row=first(BigInt(u),BigInt(v));
    if(!row)throw Error("uncovered ratio "+u+","+v);
    tested++;
    maxPrime=Math.max(maxPrime,row.p);
    counts[row.p]=(counts[row.p]||0)+1;
  }
  console.log(JSON.stringify({tested,maxPrime,counts},null,2));
} else {
  const u=BigInt(process.argv[2]||1),v=BigInt(process.argv[3]||5);
  if(u<=0n||u>v||!(u%2n&&v%2n)||gcd(u,v)!==1n)throw Error("require positive primitive odd u<=v");
  const row=process.argv[4]?projective(u,v,Number(process.argv[4])):first(u,v);
  console.log(JSON.stringify({u:String(u),v:String(v),result:row}));
}
