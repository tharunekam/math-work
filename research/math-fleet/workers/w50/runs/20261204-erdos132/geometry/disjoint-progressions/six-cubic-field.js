/* Cubic power-basis arithmetic for the few cubic exceptional parameter heights. */
'use strict';
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){const t=a%b;a=b;b=t;}return a;}
function cubic(poly){
 const p=poly.map(BigInt),[A,B,C,D]=p;
 function el(a,b=0n,c=0n,d=1n){if(!d)throw Error('zero cubic denominator');let g=[a,b,c,d].reduce(gcd,0n);if(d<0n)g=-g;return [a/g,b/g,c/g,d/g];}
 const n=x=>el(BigInt(x)),r=x=>{const [a,b='1']=x.split('/');return el(BigInt(a),0n,0n,BigInt(b));};
 const zero=n(0),one=n(1),s=el(0n,1n),s2=el(0n,0n,1n);
 const add=(a,b)=>el(a[0]*b[3]+b[0]*a[3],a[1]*b[3]+b[1]*a[3],a[2]*b[3]+b[2]*a[3],a[3]*b[3]);
 const neg=a=>[-a[0],-a[1],-a[2],a[3]],sub=(a,b)=>add(a,neg(b)),sc=(a,k)=>el(a[0]*BigInt(k),a[1]*BigInt(k),a[2]*BigInt(k),a[3]);
 function mul(a,b){const u=a[0]*b[0],v=a[0]*b[1]+a[1]*b[0],w=a[0]*b[2]+a[1]*b[1]+a[2]*b[0],h=a[1]*b[2]+a[2]*b[1],j=a[2]*b[2];
  return el(D*D*u-D*A*h+A*C*j,D*D*v-D*B*h+(B*C-A*D)*j,D*D*w-D*C*h+(C*C-B*D)*j,D*D*a[3]*b[3]);}
 function inv(a){
  const cols=[a,mul(a,s),mul(a,s2)],l=cols.reduce((d,x)=>d/gcd(d,x[3])*x[3],1n);
  const m=cols.map(v=>v.slice(0,3).map(n=>n*(l/v[3]))),[u,v,w]=m;
  const n=[v[1]*w[2]-v[2]*w[1],w[1]*u[2]-w[2]*u[1],u[1]*v[2]-u[2]*v[1]],det=n[0]*u[0]+n[1]*v[0]+n[2]*w[0];
  return el(l*n[0],l*n[1],l*n[2],det);
 }
 const div=(a,b)=>mul(a,inv(b)),eq=(a,b)=>a.every((x,j)=>x===b[j]),is0=a=>!a[0]&&!a[1]&&!a[2],sq=a=>mul(a,a);
 const affine=q=>add(r(q[0]),mul(r(q[1]),s));return {p,el,n,r,zero,one,s,add,neg,sub,sc,mul,inv,div,eq,is0,sq,affine};
}
module.exports={cubic};
