"use strict";
// Standalone scalar ledger for n >= 425000. Every positive envelope coefficient is rounded upwards.
const N=425000, M=2.649, l=1.028, rho=Math.sqrt(6/N), dv=36, dv1=9.96, sm=8;
const A=42.04, B=19.85, F=M*Math.sqrt(2), gate=.03, edge=1.134;
const K=[0,107,278,515,818,1188], g=[0,105,134,163,192,221];
const al=.38*Math.exp(-2*gate)-2*Math.SQRT2*M*M*rho, q=8/(4*Math.sqrt(N)), con=(1-al+q)/(1-q);
const den=1-Math.SQRT2*M*M*rho, av=M*M*(M+edge)/den;
const forcing=(1+2/al)*(M*av*6/N+2*M*edge*.656*6**(2/3)/N**(2/3));
function demand(b){if(!b)throw Error("ledger bound failed");}
demand(al>.28329&&con<.722&&8/(1-q)<8.03&&forcing<.027&&M*M*(M+2*edge)/den<dv);
demand(2*(8*N/l**2)**2*.722**(Math.floor(Math.sqrt(N)/4)-5)*N<.001);
for(let r=1;r<=5;r++){
 demand(8.03*(r/(1-.722)+.722/(1-.722)**2)+1<=g[r]);
 demand(((1+g[r]/N)**r/(1-8*r*(r-1)/(2*N))-1)*N < K[r]);
}
demand(M**3*(.5+2*rho)/(1-2*M*M*rho)<dv1&&M*M+dv/l<A&&2*Math.SQRT2*M*M<B);
const h=[0,0,75.05,93.61,112.20], h5=110.82;
for(let r=2;r<=4;r++)demand(((1+K[r]/N)*g[r]+r*sm)/2<h[r]);
demand((1+K[5]/N)*g[5]/2<h5);
const T0=2*M*dv*sm/l**2+2*M**4+2*M**3*dv1;
const X=[dv*sm/l+M*M,2*M**4+Math.SQRT2*(2*M**3*dv+M**4)*rho,24*M**4];
const j40=h5*A+4*sm*K[5], j41=h5*B;
function expand(r,v0,v1,v2,terminal){
 const hc=h[r+1],Bm=K[r+1]+(r+1)*sm;
 const p=[r*sm*Bm+(dv/l+M*M)*hc+T0+r*r*sm**2+(r-1)*X[0],
 (2+2*r)*M*M*hc+F*rho*(dv*hc+M*v0)+(r-1)*X[1],
 (terminal?F*6*M*v1:F*rho*M*v1)+(r-1)*X[2]];
 if(!terminal)p.push(F*rho*M*v2);
 return p;
}
const j=expand(3,j40,j41,0,true), p=expand(2,j[0],j[1],j[2],false);
const b=[dv*h[2]+M*p[0],...p.slice(1).map(a=>M*a)], beta=Math.sqrt(2*.656)*Math.cbrt(6/N);
const H2=K[2]+2*sm;
const z=[H2*(M*dv1+M*M)/N+dv1*h[2]/l+M*M*h[2],
 2*H2*M*M*beta+2*M*M*h[2]*(rho+beta)+F*rho*b[0],...b.slice(1).map(v=>F*rho*v)];
const nz=K[1]+2*sm+1, residual=M*dv1*nz+M*M*z.reduce((a,v,i)=>a+v/(i+1),0);
const lost=M*M*nz+(M*M+M*dv1)*sm, w=2*M**4+2*M**3*dv1, u=4*M**6+3*M**5*dv1;
const total=(residual+lost+w)/N+u/N**2;
demand(total<.0403&&.0403<11/256);
console.log(JSON.stringify({al,con,forcing,T0,X,j,p,z,residual,lost,w,u,total},null,2));
