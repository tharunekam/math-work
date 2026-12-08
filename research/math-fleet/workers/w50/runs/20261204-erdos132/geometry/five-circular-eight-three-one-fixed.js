'use strict';
const {modelZeroPencil}=require('./high-model-zero/pencil.js');
function oneFixedWords(){
 const K=modelZeroPencil({H:[[2,0],[0,2],[1,1],[1,-1]]}),{m,add,sub,mul,one}=K,Z=new Map(),two=add(one,one),A=[[1,0],[-1,0],[0,1],[0,-1]].map(t=>m(...t)),B=[[1,0],[-1,0],[0,1],[0,-1]].map(([x,y])=>m(-x,-y));
 const pp=(p,e=0)=>new Map(p.size?[[e,p]]:[]),pa=(...polys)=>{const h=new Map();for(const p of polys)for(const [i,v] of p){const w=add(h.get(i)||Z,v);if(w.size)h.set(i,w);else h.delete(i);}return h;},ps=(p,v)=>new Map([...p].map(([i,x])=>[i,mul(x,v)]).filter(t=>t[1].size)),pd=(p,q)=>pa(p,ps(q,m(0,0,-1n))),shift=(p,j)=>new Map([...p].map(([i,x])=>[i+j,x])),pm=(p,q)=>pa(...[...q].map(([i,v])=>shift(ps(p,v),i))),moving=A.map((t,i)=>pd(pp(two),pa(pp(B[i],1),pp(t,-1)))),fixed=K.D.map(t=>pp(t)),U=sub(A[0],A[1]),V=sub(A[2],A[3]),records=[];
 for(let h=0;h<4;h++)for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)if(a!==b&&a!==c&&b!==c)records.push({word:[h,a,b,c]});
 function fromLabels(labels){const all=[...fixed,...moving],L=labels.map(i=>all[i]),u=sub(B[1],B[0]),v=sub(A[1],A[0]),x=sub(B[2],B[0]),y=sub(A[2],A[0]),den=sub(mul(u,y),mul(v,x)),G=pd(L[0],L[1]),H=pd(L[0],L[2]),X=pd(ps(G,y),ps(H,v)),Y=pd(ps(H,u),ps(G,x)),base=pa(ps(L[0],den),ps(X,B[0]),ps(Y,A[0])),norm=pd(pm(X,Y),ps(pd(base,pp(den)),den)),line=pd(ps(pd(L[0],L[1]),V),ps(pd(L[2],L[3]),U)),fifth=pd(base,pa(shift(X,-1),shift(Y,1))),options=[...fixed,...moving].map(j=>pd(fifth,ps(j,den)));
 return {den,X,Y,norm,line,options};}
 function systems([h,a,b,c]){return fromLabels([4+a,4+b,4+c,h]);}
 return {K,records,systems,fromLabels};}
module.exports={oneFixedWords};
