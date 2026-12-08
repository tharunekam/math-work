'use strict';
const {modelZeroPencil}=require('./high-model-zero/pencil.js');
function permutationRecords(){const K=modelZeroPencil({H:[[2,0],[0,2],[1,1],[1,-1]]}),{one,m,add,sub,mul}=K,ps=[[1,0],[-1,0],[0,1],[0,-1]],A=ps.map(t=>m(...t)),B=ps.map(([x,y])=>m(-x,-y)),all=[];for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)if(new Set([a,b,c,d]).size===4)all.push([a,b,c,d]);const G=all.filter(g=>(g[0]>>1)===(g[1]>>1)),id=[0,1,2,3],reflect=[1,0,3,2],rep=new Map();
 for(const w of all){if(w.join()===id.join()||w.join()===reflect.join())continue;const orb=[...new Set(G.map(g=>g.map((_,i)=>g[w[g.indexOf(i)]]).join()))].sort();rep.set(orb[0],orb);}
 const records=[...rep].map(([key,orbit])=>({word:key.split(',').map(Number),orbit}));
 function build(w){const u=sub(B[1],B[0]),v=sub(A[1],A[0]),x=sub(B[2],B[0]),y=sub(A[2],A[0]),z=sub(B[3],B[0]),t=sub(A[3],A[0]),bp=k=>sub(B[w[k]],B[w[0]]),ap=k=>sub(A[w[k]],A[w[0]]),den=sub(mul(u,y),mul(v,x)),P=sub(mul(bp(1),y),mul(v,bp(2))),Q=sub(mul(ap(1),y),mul(v,ap(2))),E=sub(mul(u,bp(2)),mul(x,bp(1))),F=sub(mul(u,ap(2)),mul(x,ap(1))),C=sub(add(mul(z,P),mul(t,E)),mul(den,bp(3))),D=sub(mul(den,ap(3)),add(mul(z,Q),mul(t,F))),U=add(mul(P,D),mul(Q,C)),V=add(mul(E,D),mul(F,C)),k2=mul(den,den),cd=mul(C,D),denom=mul(k2,cd),L=sub(mul(U,V),denom),H=sub(add(mul(U,B[0]),mul(V,A[0])),mul(den,add(mul(D,B[w[0]]),mul(C,A[w[0]])))),J=mul(mul(den,D),H),r=sub(mul(denom,mul(H,H)),mul(L,L)),num=mul(sub(U,mul(den,D)),sub(V,mul(den,C))),options=K.D.map(h=>sub(num,mul(denom,h)));
 for(let k=0;k<4;k++)options.push(add(mul(sub(num,add(denom,denom)),J),mul(mul(mul(k2,D),add(mul(D,B[k]),mul(C,A[k]))),L)));
 return {r,off:L,central:one,forbidden:[den,C,D,J],options:[options],J,L};}
 return {K,records,build};}
module.exports={permutationRecords};
