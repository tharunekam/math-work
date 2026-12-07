export function twoLegTerms(B,C,i,j,phase){
 const D=3**12,mod=x=>(x%4+4)%4,T=(h,v)=>({h:mod(h),c:0,v});
 const opp=x=>T(x.h+2,x.v),bar=x=>T(-x.h,x.v.map(n=>-n)),mul=(x,y)=>T(x.h+y.h,x.v.map((q,j)=>q+y.v[j]));
 const X=[T(0,[0,0,0]),T(B,[1,0,0]),T(C,[0,1,0])],eps=T(phase,[0,0,1]);
 function tilted(u,q){return [X[u],opp(mul(mul(X[u],X[u]),bar(X[q]))),opp(X[3-u-q])];}
 const v=tilted(0,i),w=tilted(1,j),prod=v.flatMap(x=>w.map(y=>mul(x,bar(y))));
 return [...prod,...prod.map(x=>opp(mul(eps,bar(x))))];
}
