export function collarTerms(A,Q,phase,kind){const D=3**12,mod=(x,n)=>(x%n+n)%n,add=(v,w)=>v.map((x,i)=>x+w[i]);
 const T=(h,c,v)=>({h:mod(h,4),c:mod(c,D),v}), flip=t=>T(t.h+2,t.c,t.v),bar=t=>T(-t.h,-t.c,t.v.map(x=>-x)),mul=(t,u)=>T(t.h+u.h,t.c+u.c,add(t.v,u.v));
 const a=T(A,0,[1,0,0]),q=T(Q,0,[0,1,0]),one=T(0,0,[0,0,0]),tau=T(2,2*(D/3),[0,0,0]),h=T(phase,0,[0,0,1]);
 const Y=[a,flip(q)],v=[...Y,flip(one)],w=[...Y,flip(tau)],P=kind===0?v:kind===1?w:v.flatMap(t=>w.map(u=>mul(t,bar(u))));
 return [...P,...P.map(t=>flip(mul(h,bar(t))))];
}