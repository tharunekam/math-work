/* Quadratic number field with an optionally rational parameter, in the power basis. */
'use strict';
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){const t=a%b;a=b;b=t;}return a;}
function field(poly){
 if(poly.length===4)return require("./six-cubic-field.js").cubic(poly);
 const p=poly.map(BigInt),[p0,p1]=p,p2=p[2]||0n;
 function el(a,b=0n,d=1n){
  if(!p2&&b){a=a*p1-b*p0;d*=p1;b=0n;}
  if(!d)throw Error('field division by zero');let g=gcd(d,gcd(a,b));if(d<0n)g=-g;
  return [a/g,b/g,d/g];
 }
 const n=x=>el(BigInt(x)),r=x=>{const [a,b='1']=x.split('/');return el(BigInt(a),0n,BigInt(b));};
 const zero=n(0),one=n(1),s=el(0n,1n);
 const add=(x,y)=>el(x[0]*y[2]+y[0]*x[2],x[1]*y[2]+y[1]*x[2],x[2]*y[2]);
 const neg=x=>[-x[0],-x[1],x[2]],sub=(x,y)=>add(x,neg(y)),sc=(x,k)=>el(x[0]*BigInt(k),x[1]*BigInt(k),x[2]);
 function mul(x,y){const [a,b,d]=x,[g,h,l]=y;if(!b||!h)return el(a*g,a*h+b*g,d*l);
 return el(a*g*p2-b*h*p0,(a*h+b*g)*p2-b*h*p1,d*l*p2);}
 function inv(x){const [a,b,d]=x;if(!b)return el(d,0n,a);return el(d*(a*p2-b*p1),-d*b*p2,a*a*p2-a*b*p1+b*b*p0);}
 const div=(x,y)=>mul(x,inv(y)),eq=(x,y)=>x[0]===y[0]&&x[1]===y[1]&&x[2]===y[2],is0=x=>!x[0]&&!x[1],sq=x=>mul(x,x);
 const affine=q=>add(r(q[0]),mul(r(q[1]),s));return {p,el,n,r,zero,one,s,add,neg,sub,sc,mul,inv,div,eq,is0,sq,affine};
}
function chart(shape){
 const F=field(shape.p),{n,zero,one,add,sub,sc,mul,div,is0,sq,affine}=F;
 const [t,c,X,Y,H]=shape.q.map(affine),D=sub(t,sq(c));let k,m,center,step;
 if(is0(D)){k=X;m=H;center=[zero,one];step=[c,zero];}
 else{k=c;m=t;const b=div(sub(Y,mul(c,X)),D);center=[sub(X,mul(c,b)),b];step=[zero,one];}
 const P=[[n(-1),zero],[zero,zero],[one,zero],center.map((v,i)=>sub(v,step[i])),center,center.map((v,i)=>add(v,step[i]))];
 const norm=([x,y])=>add(add(sq(x),sc(mul(k,mul(x,y)),2)),mul(m,sq(y))),N=P.map(norm),ls=new Map(),E=[];
 for(let j=0;j<6;j++)for(let i=0;i<j;i++){
  const d=P[j].map((v,l)=>sub(v,P[i][l])),v=norm(d);ls.set(v.join(),v);E.push({i,j,a:sc(d[0],2),b:sc(d[1],2),C:sub(N[j],N[i])});
 }
 if(ls.size!==(shape.colors||6))throw Error('physical exact palette count');
 return {F,k,m,D:sub(m,sq(k)),P,N,E,old:[...ls.values()]};
}
module.exports={gcd,field,chart};
