'use strict';
const {modelZeroPencil}=require('./high-model-zero/pencil.js'),{onlyNondegenerate,commonProjection}=require('./six-higher-model-three-step-projection.js');
function reflectedCoreObservers(){const K=modelZeroPencil({H:[[2,0],[0,2],[1,1],[1,-1]]}),{one,m,mul,add,sub}=K,A=[[1,0],[-1,0],[0,1],[0,-1]].map(t=>m(...t)),B=[[1,0],[-1,0],[0,1],[0,-1]].map(([x,y])=>m(-x,-y)),two=add(one,one),discs=K.D.slice(),records=[];
 for(let i=0;i<4;i++)for(let j=0;j<i;j++)discs.push(sub(K.D[i],K.D[j]));for(const mode of [0,1])for(let c=0;c<4;c++)for(let d=0;d<4;d++)if(mode||c!==d)records.push({word:[mode,c,d]});
 function build([mode,c,d]){const [a,b,t,v]=mode?[0,2,1,3]:[0,1,2,3],X=sub(add(A[a],A[b]),mul(mul(A[a],A[b]),B[t])),Y=sub(add(B[a],B[b]),mul(mul(B[a],B[b]),A[t])),N=mul(X,Y),S=add(one,N),off=sub(N,one),distance=k=>sub(S,add(mul(X,B[k]),mul(Y,A[k]))),dc=distance(t),dd=distance(v),h=sub(two,dc),j=sub(two,dd);
 const forbidden=[];for(const f of [dc,dd])for(const old of K.D)forbidden.push(sub(f,old));let r,options;
 if(c!==d){const den=sub(mul(B[c],A[d]),mul(B[d],A[c])),J=sub(mul(h,A[d]),mul(j,A[c])),I=sub(mul(B[c],j),mul(B[d],h)),num=sub(mul(S,den),add(mul(X,I),mul(Y,J))),mov=A.map((a,i)=>sub(mul(two,den),add(mul(J,B[i]),mul(I,a))));r=sub(mul(J,I),mul(den,den));options=[...K.D.map(k=>sub(num,mul(den,k))),...mov.map(t=>sub(num,t))];forbidden.push(den);for(let i=0;i<4;i++){forbidden.push(mov[i]);for(const k of K.D)forbidden.push(sub(mov[i],mul(den,k)));for(let l=0;l<i;l++)forbidden.push(sub(mov[i],mov[l]));}
 }else{r=sub(dc,dd);const lines=K.D.map(k=>[Y,X,sub(S,k)]);for(let k=0;k<4;k++)lines.push([sub(Y,B[k]),sub(X,A[k]),off]);options=lines.map(([a,b,g])=>{const den=sub(mul(B[c],b),mul(a,A[c])),J=sub(mul(h,b),mul(g,A[c])),I=sub(mul(B[c],g),mul(a,h));return sub(mul(J,I),mul(den,den));});}
 return {r,off,central:one,forbidden,options:[options]};}
 function seed(id){const z=build(records[id].word),ex=[z.off,...z.forbidden,...discs];if(ex.some(t=>!t.size))return [];if(!z.r.size)throw Error('identically zero reflected-core norm '+id);return onlyNondegenerate(K.rect(z.r),ex.map(K.rect));}
 function project(id){const v=seed(id),z=build(records[id].word);if(!v.length)return {id,polys:[]};const p=commonProjection(v,z.options.filter(g=>g.every(x=>x.size)).map(g=>g.map(K.rect)),[1,2,4],true);return p===null?{id,wild:true}:{id,polys:p};}
 return {K,records,build,seed,project};}
module.exports={reflectedCoreObservers};
