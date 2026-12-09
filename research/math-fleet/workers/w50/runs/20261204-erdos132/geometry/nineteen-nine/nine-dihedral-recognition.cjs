'use strict';
function verify(data){
 const square=v=>[v[0]**2,2*v[0]*v[1],v[1]**2,2*v[0]*v[2],2*v[1]*v[2],v[2]**2];
 const subtract=(a,b)=>a.map((v,j)=>v-b[j]);
 const distances=Array.from({length:9},()=>[]);
 for(let a=0;a<9;a++)for(let b=a+1;b<9;b++){
  const X=square(subtract(data.coordinatesTwice[a][0],data.coordinatesTwice[b][0]));
  const U=square(subtract(data.coordinatesTwice[a][1],data.coordinatesTwice[b][1]));
  distances[a][b]=distances[b][a]=X.map((v,j)=>3*v+U[j]);
 }
 const rows=[];
 for(const record of data.cases){
  const matrix=Array.from({length:9},()=>[]);let serial=0;
  for(let a=0;a<9;a++)for(let b=a+1;b<9;b++){
   const label=+record.word[serial++],p=distances[record.vertices[a]][record.vertices[b]];
   const expected=record.labels[label];
   const actual=record.kind==='line'?[4*p[0],6*p[1]+4*p[3],9*p[2]+6*p[4]+4*p[5]]:
    [p[0]-3*p[2],p[1],0,p[3]+(record.kind==='conic'?6*p[2]:0),p[4],p[5]+(record.kind==='conic'?6:3)*p[2]];
   if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error('distance polynomial '+record.source+' '+a+' '+b);
   matrix[a][b]=matrix[b][a]=label;
  }
  const inverse=Array(9);record.vertices.forEach((v,j)=>inverse[v]=j);
  const permutations=[data.rotation,data.reflection].map(p=>record.vertices.map(v=>inverse[p[v]]));
  for(const p of permutations)for(let a=0;a<9;a++)for(let b=a+1;b<9;b++){
   if(matrix[a][b]!==matrix[p[a]][p[b]])throw Error('color automorphism '+record.source);
  }
  rows.push({source:record.source,checkedPairs:36,rotation:permutations[0],reflection:permutations[1],passed:true});
 }
 const multiply=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c;};
 const {D,Nx,Nu}=data.parameter,A=multiply(subtract(Nx,D),subtract(Nx,D)),B=multiply(Nu,Nu),C=multiply(D,D);
 if(A.some((x,j)=>3*x+B[j]-9*C[j]))throw Error('conic parameterization');
 return {rows,checkedPairs:108,parameterIdentity:true,passed:true};
}
const data=require('./nine-dihedral-recognition.json');
module.exports={run:()=>verify(data)};
if(require.main===module)console.log(JSON.stringify(verify(data)));
