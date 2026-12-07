"use strict";
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){const r=a%b;a=b;b=r;}return a;}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];}
function plus([a,b],[c,d]){return q(a*d+b*c,b*d);}
function times([a,b],[c,d]){return q(a*c,b*d);}
function div([a,b],[c,d]){return q(a*d,b*c);}
function neg([a,b]){return [-a,b];}
function cube(a){return times(a,times(a,a));}
function approx([a,b]){return Number(a*10n**9n/b)/1e9;}
function run(t,sgn,cs,py=[3,4,5]){
 let k2=0n,k3=0n,k4=0n;for(const v of t){const w=BigInt(v);k2+=w**2n;k3+=w**3n;k4+=w**4n;}
 if(t.reduce((x,y)=>x+y,0)!==0)throw Error("centering");
 const v4=q(BigInt(t.length)*k4,k2*k2),v3sq=q(BigInt(t.length)*k3*k3,k2**3n),lam=q(py[0]*sgn,py[2]),a=q(py[0]**2,py[1]**2),b=q(py[0]*py[2]*sgn,py[1]**2),F=q(py[2],py[1]);
 const a2=times(a,a),aa=plus(times(q(3,2),a2),times(q(1,2),a));
 const quart=times(times(q(3,2),a2),v4);
 const triple=times(v3sq,plus(times(a2,plus(a,b)),times(q(2,3),plus(cube(a),cube(b)))));
 const K=plus(plus(aa,neg(quart)),neg(triple)),out=[];
 for(const mult of cs){const n=t.length*mult,N=BigInt(n),s2=BigInt(mult)*k2,p=[1n];
  for(let h=0;h<mult;h++)for(const v of t){const w=BigInt(v);p.push(0n);for(let j=p.length-1;j>=1;j--)p[j]+=p[j-1]*w;}
  let H=q(1),w=q(1);for(let k=1;k<=n;k++){
   w=times(w,times(neg(lam),q(N*BigInt(k),(N-BigInt(k)+1n)*s2)));
   H=plus(H,times(w,q(p[k]*p[k])));
  }
  const first=times(q(N),plus(div(H,F),q(-1))),err=times(q(N),plus(first,neg(K)));
  if(5n*(err[0]<0n?-err[0]:err[0])>200n*err[1])throw Error("second-order diagnostic");
  out.push({n,nRatioMinusOne:approx(first),predictedFirstCoefficient:approx(K),scaledSecondRemainder:approx(err)});
 }
 return {template:t,signedEigenvalue:lam.join("/"),firstCoefficient:K.join("/"),orders:out};
}
console.log(JSON.stringify({rankOneControls:[run([-1,1],1,[12,24,48,96,192]),run([-1,1],-1,[12,24,48,96,192]),run([-1,-1,2],1,[8,16,32,64,128]),run([-1,-1,2],-1,[8,16,32,64,128]),run([-1,-1,2],1,[8,16,32,64,128],[8,15,17]),run([-1,-1,2],-1,[8,16,32,64,128],[8,15,17])]},null,2));
