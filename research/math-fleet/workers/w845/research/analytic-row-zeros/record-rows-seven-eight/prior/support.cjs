'use strict'
// node support.cjs
const rows=[[1,574922,0,0,809337,0,0],[2,655027,0,0,859506,1,0],[3,780408,2,1,887302,2,2],[4,738752,1,0,882826,1,0],[5,809957,3,0,930111,2,1],[6,787305,2,2,899583,6,0],[7,762833,6,0,886655,8,2],[8,779381,1,0,936674,6,0],[9,760248,2,8,893005,3,0]]
const n=10080,s=Array(n).fill(0);s[0]=1
for(let k=1;k<=9;k++)for(let t=k;t<n;t++)s[t]^=s[t-k]
const scale=1000000n
function cmp(k,r,u,v){
 let f=0;while(!s[(k*f+r)%n])f++
 const J=200;let a=0n
 for(let j=1;j<=J;j++)a=a*v+(s[(k*(j+f)+r)%n]?u**BigInt(j):0n)
 const den=v**BigInt(J)
 // The unsigned support tail is bounded above by the unrestricted geometric tail.
 const lo=a-den,hi=(a-den)*(v-u)+u**BigInt(J+1)
 return {smaller:hi<0n,larger:lo>0n,first:f}
}
const table=[]
for(const [k,t,r,f,u,z,g] of rows){
 for(const [mod,tau,res,first,exponent] of [[k,t,r,f,1],[2*k,u,z,g,2]]){
  const v=scale**BigInt(exponent),lb=BigInt(tau)**BigInt(exponent),ub=BigInt(tau+1)**BigInt(exponent)
  const inner=cmp(mod,res,lb,v);if(!inner.smaller||inner.first!==first)throw Error('inner bound')
  for(let o=0;o<mod;o++)if(!cmp(mod,o,ub,v).larger)throw Error('maximal scalar threshold')
 }
 table.push({row:k,disk_lower_millionths:t,winning_residue:r,leading_index:f,imaginary_lower_millionths:u,winning_residue_mod_2k:z,leading_index_mod_2k:g})
}
console.log(JSON.stringify(table,null,2))
