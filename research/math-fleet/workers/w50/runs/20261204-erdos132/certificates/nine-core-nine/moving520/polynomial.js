'use strict';
const trim=a=>{let n=a.length;while(n&&a[n-1]===0n)n--;return a.slice(0,n);};
function add(a,b,sign=1n){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+sign*(b[i]||0n)));}
const sub=(a,b)=>add(a,b,-1n);
function mul(a,b){if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c);}
const scale=(a,n)=>trim(a.map(x=>x*BigInt(n)));
const square=a=>mul(a,a);
function gcdInt(a,b){while(b){[a,b]=[b,a%b];}return a<0n?-a:a;}
function primitive(a){a=trim(a);if(!a.length)return a;let g=a.reduce(gcdInt,0n);if(a.at(-1)<0n)g=-g;return a.map(x=>x/g);}
function remainder(a,b){if(!b.length)throw Error('division by zero');a=primitive(a);b=primitive(b);
 while(a.length>=b.length){const k=a.length-b.length,p=a.at(-1),q=b.at(-1),d=gcdInt(p,q);
  a=primitive(sub(scale(a,q/d),[...Array(k).fill(0n),...scale(b,p/d)]));}
 return a;}
function gcd(a,b){a=primitive(a);b=primitive(b);while(b.length){[a,b]=[b,remainder(a,b)];}return a;}
function quotient(a,b){a=primitive(a);b=primitive(b);if(!b.length)throw Error('zero divisor');
 const c=Array(Math.max(0,a.length-b.length+1)).fill(0n);
 while(a.length>=b.length){const k=a.length-b.length,x=a.at(-1),y=b.at(-1);
  if(x%y!==0n)throw Error('nonintegral exact polynomial quotient');
  const t=x/y;c[k]=t;a=sub(a,[...Array(k).fill(0n),...scale(b,t)]);}
 if(a.length)throw Error('inexact polynomial quotient');return primitive(c);}
function radical(a){a=primitive(a);if(a.length<2)return a;return quotient(a,gcd(a,a.slice(1).map((x,i)=>x*BigInt(i+1))));}
const key=a=>primitive(a).join(',');
const S=[0n,1n],one=[1n];
const q=(x,y)=>add(add(square(x),mul(x,y)),square(y));
function anchors(){const T=sub(one,S);return [[[],[]],[one,[]],[[],one],[S,[]],[T,[]],[[],S],[[],T],[S,T],[T,S]];}
function palette(){const v=mul(S,sub(one,S));return [one,sub(one,scale(v,4)),square(S),square(sub(one,S)),sub(one,v),sub(one,scale(v,3))];}
module.exports={trim,add,sub,mul,scale,square,gcdInt,primitive,remainder,gcd,quotient,radical,key,S,one,q,anchors,palette};
