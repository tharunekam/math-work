export function simpleArm(B,C,Q,h,k){const D=3**12,m=x=>(x%4+4)%4,mod=x=>(x%D+D)%D,
 T=(h,v)=>({h:m(h),c:0,v}),add=(a,b)=>a.map((x,i)=>x+b[i]),neg=t=>T(t.h+2,t.v),bar=t=>T(-t.h,t.v.map(x=>-x)),mult=(a,b)=>T(a.h+b.h,add(a.v,b.v));
 const E=(i)=>[0,1,2,3].map(x=>Number(x===i)),A=T(0,E(-1)),b=T(B,E(0)),c=T(C,E(1)),q=T(Q,E(2)),eps=T(h,E(3));
 const Y=[A,neg(q)],u=[...Y,neg(b)],v=[...Y,neg(c)];
 const W=k===0?u:k===1?v:u.flatMap(x=>v.map(y=>mult(x,bar(y))));return [...W,...W.map(x=>neg(mult(eps,bar(x))))];
}