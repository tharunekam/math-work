'use strict';
const {modelZeroPencil}=require('./high-model-zero/pencil.js');
function repeatedMovingRecords(){
 const K=modelZeroPencil({H:[[2,0],[0,2],[1,1],[1,-1]]}),{m,one,add,sub,mul}=K,pins=[[1,0],[-1,0],[0,1],[0,-1]],records=[],A=pins.map(([a,b])=>m(a,b)),bar=pins.map(([a,b])=>m(-a,-b));
 for(const i of [0,1])for(const j of [2,3])for(let u=0;u<4;u++)for(let v=0;v<4;v++)if(v!==u)for(let w=0;w<4;w++)if(w!==u&&w!==v)records.push({word:[i,j,u,v,w]});
 function build([i,j,b0,b1,b2]){const cont=[i,1-i,5-j],T=mul(A[i],A[j]),S=cont.map(k=>add(bar[k],mul(A[k],mul(bar[i],bar[j])))),M=sub(S[1],S[0]),N=sub(S[2],S[0]),u=sub(bar[b1],bar[b0]),v=sub(A[b1],A[b0]),x=sub(bar[b2],bar[b0]),y=sub(A[b2],A[b0]);
 const C=sub(mul(N,u),mul(M,x)),D=sub(mul(M,y),mul(N,v)),E=sub(mul(u,y),mul(v,x)),L=sub(mul(E,E),mul(mul(C,D),T)),H=sub(sub(mul(E,S[0]),mul(D,bar[b0])),mul(C,A[b0])),J=mul(mul(T,D),H),r=sub(mul(mul(C,D),mul(mul(T,T),mul(H,H))),mul(L,L));
 const cdt=mul(mul(C,D),T),V=mul(sub(E,D),sub(E,mul(C,T))),options=K.D.map(h=>sub(V,mul(cdt,h)));
 for(let k=0;k<4;k++)options.push(add(mul(sub(V,add(cdt,cdt)),J),mul(mul(mul(D,T),add(mul(D,bar[k]),mul(C,A[k]))),L)));
 return {r,off:L,central:one,forbidden:[C,D,E,J],options:[options],J,L,T};}
 return {K,records,build};
}
module.exports={repeatedMovingRecords};
