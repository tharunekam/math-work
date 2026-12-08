'use strict';
const {modelZeroPencil}=require('./high-model-zero/pencil.js');
function twoFixedWords(){
 const K=modelZeroPencil({H:[[2,0],[0,2],[1,1],[1,-1]]}),{m,one,add,sub,mul}=K,two=add(one,one),zero=new Map(),pins=[[1,0],[-1,0],[0,1],[0,-1]],A=pins.map(t=>m(...t)),B=pins.map(([x,y])=>m(-x,-y)),records=[];
 const z=()=>new Map(),pp=(p,n=0)=>new Map(p.size?[[n,p]]:[]),pa=(...q)=>{const h=z();for(const p of q)for(const [i,v] of p){const u=add(h.get(i)||zero,v);if(u.size)h.set(i,u);else h.delete(i);}return h;},ps=(p,v)=>new Map([...p].map(([i,x])=>[i,mul(x,v)]).filter(t=>t[1].size)),pm=(p,q)=>pa(...[...q].map(([i,x])=>new Map([...ps(p,x)].map(([j,v])=>[i+j,v])))),minus=p=>ps(p,m(0,0,-1n)),pd=(p,q)=>pa(p,minus(q)),shift=(p,k)=>new Map([...p].map(([i,v])=>[i+k,v]));
 const fixed=K.D.map(h=>pp(h)),moving=A.map((a,k)=>pd(pp(two),pa(pp(B[k],1),pp(a,-1)))),U=sub(A[0],A[1]),V=sub(A[2],A[3]);
 for(const mode of [0,1])for(let a=0;a<4;a++)for(let b=0;b<4;b++)if(mode||a!==b)for(let c=0;c<4;c++)for(let d=0;d<4;d++)if(mode||c!==d)records.push({word:[mode,a,b,c,d]});
 function systems([mode,a,b,c,d]){const order=mode?[0,2,1,3]:[0,1,2,3],[i,j,k,l]=order,labels=[];for(const [t,h] of [[i,fixed[a]],[j,fixed[b]],[k,moving[c]],[l,moving[d]]])labels[t]=h;
 const u=sub(B[j],B[i]),v=sub(A[j],A[i]),x=sub(B[k],B[i]),y=sub(A[k],A[i]),den=sub(mul(u,y),mul(v,x)),G=pd(labels[i],labels[j]),H=pd(labels[i],labels[k]),X=pd(ps(G,y),ps(H,v)),Y=pd(ps(H,u),ps(G,x)),base=pa(ps(labels[i],den),ps(X,B[i]),ps(Y,A[i])),norm=pd(pm(X,Y),ps(pd(base,pp(den)),den)),line=pd(ps(pd(labels[0],labels[1]),V),ps(pd(labels[2],labels[3]),U)),toR=pd(base,pa(shift(X,-1),shift(Y,1))),options=[...fixed,...moving].map(h=>pd(toR,ps(h,den)));
 return {norm,line,X,Y,den,options};}
 function resultant(line,g){const a=line.get(-1)||zero,b=line.get(0)||zero,c=line.get(1)||zero;if(!a.size||!c.size)throw Error('unexpected missing endpoint of the phase line');
 const y=Array.from({length:5},(_,i)=>g.get(i-2)||zero),aa=[one],cc=[one],w=[two,sub(zero,b)];for(let k=1;k<=4;k++){aa.push(mul(aa.at(-1),a));cc.push(mul(cc.at(-1),c));if(k>=2)w.push(sub(mul(sub(zero,b),w.at(-1)),mul(mul(a,c),w.at(-2))));}
 let out=zero;for(let i=0;i<5;i++)for(let j=i;j<5;j++){const m=mul(mul(aa[i],cc[4-j]),mul(y[i],y[j]));out=add(out,i===j?m:mul(m,w[j-i]));}return out;}
 function build(word){const s=systems(word),r=resultant(s.line,s.norm),opts=s.options.map(t=>resultant(s.line,t));return {r,off:one,central:one,forbidden:[s.den],options:[opts]};}
 return {K,records,systems,resultant,build};
}
module.exports={twoFixedWords};
