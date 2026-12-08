'use strict';
// IEEE-754 interval arithmetic. Each outward padding is at least 16 ulps,
// and absolute padding covers subnormal ranges. All endpoints are finite.
const guard=x=>Math.abs(x)*2**-48+2**-48;
function interval(lo,hi){if(!Number.isFinite(lo)||!Number.isFinite(hi))throw Error('non-finite interval');return [lo-guard(lo),hi+guard(hi)]}
const point=x=>interval(x,x);
const plus=(a,b)=>interval(a[0]+b[0],a[1]+b[1]);
const minus=(a,b)=>interval(a[0]-b[1],a[1]-b[0]);
function times(a,b){
 const x=a[0]*b[0],y=a[0]*b[1],z=a[1]*b[0],w=a[1]*b[1];
 return interval(Math.min(x,y,z,w),Math.max(x,y,z,w));
}
function over(a,b){if(b[0]<=0&&b[1]>=0)throw Error('interval contains zero divisor');return times(a,interval(1/b[1],1/b[0]))}
const zero=a=>a[0]<=0&&a[1]>=0, overlap=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
function polynomial(p,t){let a=[0,0];for(let i=p.length-1;i>=0;i--)a=plus(times(a,t),point(Number(p[i])));return a}
const dot=(a,b)=>plus(plus(times(a[0],b[0]),times(a[1],b[1])),times(a[2],b[2]));
function matrices(p,i,j,k) {
 const [a,b]=p[i],[c,e]=p[j],[f,g]=p[k];
 const x=minus(c,a),y=minus(e,b),z=minus(f,a),v=minus(g,b);
 const det=minus(times(x,v),times(y,z)),units=[[1,0,0],[0,1,0],[0,0,1]];
 const W=units.map(u=>{
   const L=point(u[0]-u[1]),H=point(u[0]-u[2]),X=over(minus(times(L,v),times(y,H)),det),Y=over(minus(times(x,H),times(L,z)),det);
   const B=plus(point(u[0]),plus(times(a,X),times(b,Y)));
   return [B,X,Y,...p.map(([m,n])=>minus(B,plus(times(m,X),times(n,Y))))];
 });
 return W[0].map((_,j)=>W.map(row=>row[j]));
}
function radial(t,B,X,Y) {
 const chi=minus(point(4),times(t,t)),d=minus(times(point(2),Y),times(t,X));
 return minus(times(chi,minus(times(point(4),minus(B,point(1))),times(X,X))),times(d,d));
}
module.exports={interval,point,plus,minus,times,over,zero,overlap,polynomial,dot,matrices,radial};
