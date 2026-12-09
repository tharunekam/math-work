'use strict';
const alg=require('./seven-endpoint-distance-algebra.cjs');
const unit=i=>Array.from({length:5},(_,j)=>BigInt(i===j)),add=(a,b)=>a.map((v,i)=>v+b[i]),sc=(a,k)=>a.map(v=>v*BigInt(k)),sub=(a,b)=>add(a,sc(b,-1));
const [T,U,V,Z,W]=Array.from({length:5},(_,i)=>unit(i));
const palette=[sc(U,4),sc(sub(T,U),4),sc(V,4),sc(sub(T,V),4),...[-1,1].flatMap(a=>[-1,1].map(b=>sc(add(T,add(sc(Z,a),sc(W,b))),2)))];
const mons=[];for(let a=0;a<5;a++)for(let b=a;b<5;b++)for(let c=b;c<5;c++)mons.push([a,b,c]);
const pos=new Map(mons.map((m,i)=>[m.join(','),i]));
function cubic(terms){const row=Array(35).fill(0n);for(const [sign,A,B,C] of terms)for(let i=0;i<5;i++)if(A[i])for(let j=0;j<5;j++)if(B[j])for(let k=0;k<5;k++)if(C[k])row[pos.get([i,j,k].sort((a,b)=>a-b).join(','))]+=BigInt(sign)*A[i]*B[j]*C[k];return row;}
function rowsOf(seed){
 const [a,b,c,d]=seed.map(i=>palette[i]),S=sub(add(a,b),sc(T,2)),dx=sub(a,b),dy=sub(c,d),relation=sub(add(a,b),add(c,d));
 const rows=[];
 for(const [i,j]of Array.from({length:5},(_,i)=>Array.from({length:5-i},(_,j)=>[i,i+j])).flat())rows.push(cubic([[1,relation,unit(i),unit(j)]]));
 const quad=[[[1,Z,Z],[-1,U,V]],[[1,W,W],[-1,sub(T,U),sub(T,V)]],[[1,dx,dx],[-8,U,S]],[[1,dy,dy],[-8,V,S]],[[1,dx,dy],[-8,Z,S]]];
 for(const terms of quad)for(let i=0;i<5;i++)rows.push(cubic(terms.map(t=>[...t,unit(i)])));
 return {rows,exclude:[S,sub(S,sc(T,2)),...palette,...palette.flatMap((a,i)=>palette.slice(i+1).map(b=>sub(a,b)))]};
}
function seedCensus(){
 const out=[];for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)for(let c=0;c<8;c++)for(let d=0;d<8;d++)if(new Set([a,b,c,d]).size===4)out.push([a,b,c,d]);return out;
}
function getCell(seed){
 const {rows,exclude}=rowsOf(seed),extra=[],rounds=[];let cell;
 for(let k=0;k<20;k++){
  cell=alg.algebraMatrices([],Array.from({length:5},(_,i)=>i),extra,rows,true);
  if(!cell.source||!cell.target)break;
  // Zero loci of the actual nonzero linear factors have no physical point.
  const coeff=exclude.map(f=>cell.coeff[0].map((r,i)=>r.map((_,j)=>f.reduce((v,a,k)=>v+a*cell.coeff[k][i][j],0n))));
  let more=[];for(const M of coeff)more.push(...alg.extraColon({...cell,coeff:[M]}));
  // Coordinate sums are positive because a,b,c,d>0.
  more.push(...alg.extraColon(cell));rounds.push([cell.source,cell.target,more.length]);
  if(!more.length)break;extra.push(...more);
 }
 return {cell,rounds};
}
module.exports={palette,seedCensus,getCell,rowsOf};
