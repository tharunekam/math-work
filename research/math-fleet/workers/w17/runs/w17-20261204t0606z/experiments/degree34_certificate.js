"use strict";
// Exact degree-17/50 cubic certificate for the Vega weighted sparse-half research target.
// This standalone check is integer arithmetic only. It is not a Lean acceptance receipt.
const a=[1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1];
const L=[[1,0,0,1,0,-1,0,0,1,0,0,1,0,0,0,0],[0,1,0,0,1,0,1,0,1,1,1,1,1,1,0,0],[0,0,1,0,0,1,0,1,1,1,1,1,1,1,0,0],[1,0,0,1,0,0,1,0,1,1,1,1,1,1,0,0],[0,1,0,0,1,0,0,1,1,1,1,1,1,1,0,0],[-1,0,1,0,0,1,0,0,0,1,0,0,1,0,0,0],[0,1,0,1,0,0,1,0,1,1,1,1,1,1,0,0],[0,0,1,0,1,0,0,1,1,1,1,1,1,1,0,0],[1,1,1,1,1,0,1,1,3,2,2,2,2,2,1,0],[0,1,1,1,1,1,1,1,2,3,2,2,2,2,0,1],[0,1,1,1,1,0,1,1,2,2,2,2,2,1,1,0],[1,1,1,1,1,0,1,1,2,2,2,3,2,2,0,1],[0,1,1,1,1,1,1,1,2,2,2,2,3,2,1,0],[0,1,1,1,1,0,1,1,2,2,1,2,2,2,0,1],[0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,-1],[0,0,0,0,0,0,0,0,0,1,0,1,0,1,-1,1]];
const W=L.map((row,i)=>row.map((c,j)=>21*a[i]-84*c/a[j]));
if(!W.flat().every(Number.isInteger)) throw Error("nonintegral W");
const R=W[10].map((c,j)=>c+W[13][j]);
const A=a.map((_,j)=>336+168*(j===0));
const B=a.map((_,j)=>336+168*(j===5));
const ell=a.map((_,j)=>[0,5].includes(j)?1778112:[8,9,11,12].includes(j)?169344:0);
function T(i,j,k){return 88200*R[i]-A[i]*(W[10][j]*W[11][k]+W[13][j]*W[8][k])-B[i]*(W[10][j]*W[9][k]+W[13][j]*W[12][k]);}
function C(i,j,k){return T(i,j,k)-(Number(i===0)-Number(i===5))*(Number(j===0)-Number(j===5))*ell[k];}
function S(i,j,k){return C(i,j,k)+C(i,k,j)+C(j,i,k)+C(j,k,i)+C(k,i,j)+C(k,j,i);}
const result={ordered_triples:0,unordered_triples:0,min_symmetrized_coefficient:null,max_symmetrized_coefficient:null,zero_ordered_triples:0,negative_original_unordered:[],W,R,A,B,ell};
for(let i=0;i<16;i++)for(let j=0;j<16;j++)for(let k=0;k<16;k++){
  const v=S(i,j,k);if(!Number.isSafeInteger(v)||v<0)throw Error("failed "+[i,j,k]);
  result.ordered_triples++;
  result.min_symmetrized_coefficient=result.min_symmetrized_coefficient===null?v:Math.min(result.min_symmetrized_coefficient,v);
  result.max_symmetrized_coefficient=result.max_symmetrized_coefficient===null?v:Math.max(result.max_symmetrized_coefficient,v);
  if(v===0)result.zero_ordered_triples++;
  if(i<=j&&j<=k){result.unordered_triples++;const q=T(i,j,k)+T(i,k,j)+T(j,i,k)+T(j,k,i)+T(k,i,j)+T(k,j,i);if(q<0)result.negative_original_unordered.push({triple:[i,j,k],symmetrized_coefficient:q});}
}
result.all_nonnegative=true;
// For p>=0, sum p=1:
// sum T_ijk p_i p_j p_k >= (p0-p5)^2 sum ell_k p_k >=0.
// p_j=(25/2)a_j(17/50-degree_w(j)); w_i=sum W_ij p_j/1050.
// The cubic is 1050^3 times [(2/25)(w10+w13)
// -(1-2degree_w(0))(w10*w11+w13*w8)
// -(1-2degree_w(5))(w10*w9+w13*w12)].
return result;