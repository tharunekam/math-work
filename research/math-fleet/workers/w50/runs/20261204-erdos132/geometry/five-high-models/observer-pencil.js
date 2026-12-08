'use strict';
// The two regular four-point cores, normalized at 1, plus an arbitrary fifth unit phase v.
const SHAPES={
  0:{base:[[-1,0],[0,0],[1,0],[2,0]],H:[[1,0],[2,0],[3,0],[0,1],[-1,1],[-2,1],[1,1]],axes:1},
  5:{base:[[0,0],[1,0],[0,0,-1],[1,0,-1]],H:[[1,0],[1,0,-1],[0,0,-1],[0,1],[-1,1],[-1,1,-1],[0,1,-1]],axes:2}
};
function records(model,modelZeroPencil){
 const shape=SHAPES[model],K=modelZeroPencil(shape),{add,sub,mul,mon,m,one,D}=K,zero=new Map(),neg=p=>sub(zero,p);
 const phases=[...shape.base,[0,1]],rhs=phases.map(([a,b,s=1])=>[one,m(-a,-b,-BigInt(s)),m(a,b,-BigInt(s))]);
 function det(row){const [[a,b,c],[d,e,f],[g,h,k]]=row;return add(mul(a,sub(mul(e,k),mul(f,h))),mul(b,sub(mul(f,g),mul(d,k))),mul(c,sub(mul(d,h),mul(e,g))));}
 const assignments=[];
 function list(remaining,labels,push){if(!remaining){push(labels);return;}for(let i=0;i<7;i++)list(remaining-1,[...labels,i],push);}
 for(let missing=0;missing<4;missing++){const used=[0,1,2,3].filter(i=>i!==missing);
  list(3,[],ds=>assignments.push({used,ds,miss:[missing]}));}
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const used=[0,1,2,3].filter(t=>t!==i&&t!==j);
  list(2,[],ds=>assignments.push({used,ds,miss:[i,j]}));}
 function build(z){
  const rows=z.used.map((i,k)=>[...rhs[i],D[z.ds[k]]]);
  if(z.miss.length===2){const [a,b]=z.miss;rows.push([...rhs[a].map((h,k)=>sub(h,rhs[b][k])),zero]);}
  const A=rows.map(r=>r.slice(0,3)),M=det(A);if(!M.size)return null;
  const [B,Y,Z]=[0,1,2].map(k=>det(rows.map(r=>r.slice(0,3).map((v,j)=>j===k?r[3]:v))));
  const r=sub(mul(Y,Z),mul(M,sub(B,M))),off=sub(B,add(M,M)),axis1=sub(Y,mon(Z,1,0)),
   central=shape.axes===2?mul(axis1,add(Y,mon(Z,1,0))):axis1;
  function spoke(i){return add(mul(rhs[i][0],B),mul(rhs[i][1],Y),mul(rhs[i][2],Z));}
  const s=spoke(z.miss[0]),v=spoke(4),old=t=>D.map(d=>sub(t,mul(M,d)));
  // In the three-known case either omitted distance is old, or the two new ones agree.
  // Two equal fresh distances on the core already force the fifth spoke to be old.
  const options=z.miss.length===1?[[...old(s),...old(v),sub(s,v)]]:[old(v)];
  return {r,off,central,M,Y,Z,B,options};
 }
 const rec=assignments.filter(z=>{const a=build(z);return a&&a.central.size&&a.off.size;});
 return {K,build,records:rec.map((word,id)=>({id,word})),shape};
}
module.exports={SHAPES,records};