'use strict';
const m=x=>((x%3)+3)%3,enc=(a,b)=>m(a)+3*m(b),dec=x=>[x%3,Math.floor(x/3)];
const A=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a+c,b+d);},N=x=>{let[a,b]=dec(x);return enc(-a,-b);},S=(x,y)=>A(x,N(y));
const M=(x,y)=>{let[a,b]=dec(x),[c,d]=dec(y);return enc(a*c+b*d,a*d+b*c-b*d);},P=(x,n)=>Array.from({length:n}).reduce(v=>M(v,x),1),div=(x,y)=>M(x,P(y,7));
let maps=0,pairs=0,fixed=0;
for(let a=1;a<9;a++){
 let points=[null];for(let x=0;x<9;x++)for(let y=0;y<9;y++)if(P(y,2)===A(P(x,3),M(a,x)))points.push([x,y]);
 const equal=(p,q)=>p===null||q===null?p===q:p[0]===q[0]&&p[1]===q[1];
 const group=(p,q)=>{if(!p)return q;if(!q)return p;const [x,y]=p,[X,Y]=q;if(x===X&&y===N(Y))return null;
 const slope=x===X?div(a,A(y,y)):div(S(y,Y),S(x,X));const z=S(S(P(slope,2),x),X);return[z,N(A(M(slope,S(z,x)),y))];};
 for(let b=1;b<9;b++)if(A(P(b,3),M(a,b))===0){
  const fn=p=>p===null?null:[A(p[0],b),p[1]];
  for(const p of points){if(!points.some(q=>equal(q,fn(p))))throw Error('off curve');
   if(equal(p,fn(p))){if(p!==null)throw Error('affine fixed point');fixed++;}
   for(const q of points){if(!equal(fn(group(p,q)),group(fn(p),fn(q))))throw Error('failed addition');pairs++;}}
  maps++;
 }
}
console.log(JSON.stringify({field:'F9',nonidentityWildTranslations:maps,actualEllipticAdditions:pairs,fixedPoints:fixed,affineFixedPoints:0}));
