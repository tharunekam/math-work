// Node.js 20+. All row certificates use rational arithmetic with verified integer numerators.
import assert from "node:assert/strict";
import {tensor,coefficientMatrices,homogeneousRows,verify} from "./verify-harmonic-ternary.mjs";

function form(c,a,b,u,v){return tensor([u,v,a,-u,0,0,-v,b,0,c]);}
const forms=Array.from({length:5},(_,i)=>form(...Array.from({length:5},(_,j)=>Number(i===j))));
const base=coefficientMatrices(forms);
const mainGoals=[[[2,2,0,0,0],[3,1,0,0,0]],[[2,0,2,0,0],[3,0,1,0,0]],[[2,1,1,0,0]]];
const main=verify(homogeneousRows(base,4,mainGoals));
const sumAxis=[base[2],base[1].map((row,i)=>row.map((v,j)=>v-base[2][i][j])),base[3],base[4]];
const zeroAxis=verify(homogeneousRows(sumAxis,3,[[[3,0,0,0]]]));

function separatedMinor(){
  const p=1009,inv=Array(p).fill(0);
  inv[1]=1;
  for(let i=2;i<p;i++)inv[i]=p-Math.floor(p/i)*inv[p%i]%p;
  const generator=coefficientMatrices([form(1,0,0,1,0)],true)[0];
  const chosen=[33,24,21,12,9,6,13,10,7,8,34,25,18,39,14,16,40,3,19,20,27,22,23,29,11,17,26,31,28,2];
  const M=chosen.map(i=>generator.map(col=>(col[i]%p+p)%p));let det=1;
  for(let j=0;j<30;j++){
    const pivot=M[j][j];assert(pivot!==0);det=det*pivot%p;
    for(let k=j+1;k<30;k++){const f=(p-M[k][j])*inv[pivot]%p;
      for(let h=j;h<30;h++)M[k][h]=(M[k][h]+f*M[j][h])%p;}
  }
  assert.equal(det,139);
  return {rank:30,prime:p,rows:chosen,minor_mod_prime:det};
}
console.log(JSON.stringify({main,zero_axis:zeroAxis,separated:separatedMinor()},null,2));
