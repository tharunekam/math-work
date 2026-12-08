'use strict';
const {groundOfLowBank}=require('./low-seed-positions.js');
function lowSharedRadii(B) {
 const {K}=B,{O,I,C,add,sub,mul,zero}=K,axes=B.axes.filter(a=>a.bs.length===3),rows=[],seeds=[],sq=a=>mul(a,a);
 for(let i=0;i<axes.length;i++)for(let j=0;j<axes.length;j++){const U=axes[i],V=axes[j];
  for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)for(let c=0;c<3;c++)for(let e=0;e<3;e++){if(c===e)continue;
   const A=sub(U.bs[a],U.bs[b]),D=sub(V.bs[c],V.bs[e]),H=sub(mul(U.N,sq(D)),mul(V.N,sq(A)));
   if(zero(H))continue;
   const R=mul(C(2),sub(mul(U.bs[a],sq(D)),mul(V.bs[c],mul(A,D))));
   if(zero(R))continue;let id=seeds.findIndex(q=>q.axis===i&&zero(sub(mul(R,q.den),mul(H,q.num))));
   if(id<0){id=seeds.length;seeds.push({axis:i,num:R,den:H});}
   rows.push({i,j,a,b,c,e,seed:id});
  }
 }
 function model(i){const s=seeds[i];return {E:groundOfLowBank(B),lift:a=>a,den:s.den,W:axes[s.axis].v.map(x=>mul(x,s.num))};}
 return {seeds,rows,model};
}
module.exports={lowSharedRadii};
