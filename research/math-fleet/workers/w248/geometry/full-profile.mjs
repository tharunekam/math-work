import {prepareBorel,markedDirections,finiteDirections} from "./borel-chart-kernel.mjs";

export function fullProfile(n,H,outerAlready=6,progress){
 const D=H.length-1,m=H.indexOf(Math.max(...H)),boundary=D-outerAlready,initial=boundary-Number(m<boundary),need=H.map((_,j)=>{
  if(j<1||j>initial)return 0;return Math.max(j<=m?H[j-1]:0,j>=m&&j<boundary?H[j+1]:0);
 });
 const lower=Array(initial+1).fill(0),pure=Array(initial+1).fill(0),charts=[],seen=new Set,mod=v=>(v%n+n)%n;
 let cut=initial,oracle=prepareBorel(n,[1,0,0,1],cut),g=oracle.g;
 function visit(A){
  const a=mod(A[0]),c=mod(A[2]),id=g.index[a*n+c],second=g.index[a*n+mod(-c)];
  if(seen.has(id))return;if(seen.has(second))throw Error("mirror overlap");
  seen.add(id);seen.add(second);const orbit=id===second?1:2,cell=oracle.query(A),hist=Array(cut+1).fill(0);
  const ident=id===g.index[n];
  if(A.join(",")==="1,0,0,1"||A.join(",")==="0,-1,1,0"){
   const offset=Number(A[0]===0);for(let i=0;i<n;i++){const j=cell.out[i]+offset;
    if(j<=cut){lower[j]++;pure[j]++;}}
  }
  for(let i=ident?n:0;i<cell.out.length;i++){const j=cell.out[i];if(j<=cut)hist[j]++;}
  for(let j=0;j<=cut;j++)lower[j]+=2*orbit*hist[j];
  charts.push([A[0],A[2],cut,orbit,cell.pairs,hist]);if(progress)progress(charts.length,cut);
  let fresh=cut;while(fresh>0&&lower[fresh]>=need[fresh])fresh--;
  if(fresh!==cut){cut=fresh;if(cut>0)oracle=prepareBorel(n,[1,0,0,1],cut);}
 }
 for(const {A} of markedDirections(10)){if(!cut)break;visit(A);}
 if(cut)for(const A of finiteDirections(g)){if(!cut)break;visit(A);}
 if(cut)throw Error("true profile inequality failed at "+cut+" "+lower[cut]+" "+need[cut]);
 return {n,D,mode:m,outerAlready,initial,need:need.slice(0,initial+1),lower,pure,charts};
}