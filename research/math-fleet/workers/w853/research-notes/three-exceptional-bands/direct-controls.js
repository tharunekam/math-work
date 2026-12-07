"use strict";
const {capacity,tail}=require("./three-exceptional-bands");
function permanent(matrix) {
 const n=matrix.length;const value=Array(1<<n).fill(0n);value[0]=1n;
 for(let mask=0;mask<(1<<n)-1;mask++){
  let count=0,t=mask;while(t){count++;t&=t-1}
  for(let j=0;j<n;j++)if(!(mask&(1<<j)))value[mask|(1<<j)]+=value[mask]*matrix[count][j];
 }
 return value.at(-1);
}
function factorial(n){let p=1n;for(let i=2;i<=n;i++)p*=BigInt(i);return p}
function choose(n,k){let p=1n;for(let i=1;i<=k;i++)p=p*BigInt(n-i+1)/BigInt(i);return p}
function control(){let checked=0;
 for(let n=4;n<=6;n++)for(let a=1;a<n;a++)for(let b=1;b<n;b++)for(let c=1;c<n;c++){
  if(a===b||a===c||b===c)continue;
  const sizes=[a,b,c],edges=tail(sizes,n),hist=capacity(edges);
  for(const values of [[0,1,2,3],[1,0,5,1],[2,3,0,7],[3,2,4,0],[5,3,7,11],[1,0,0,0]]){
   const [base,s,t,w]=values.map(BigInt);const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0n:base));
   for(const [i,j,h]of edges){const v=s+(h<=2?t:0n)+(h===1?w:0n);A[i][j]+=v;A[j][i]+=v}
   let estimate=0n;for(let k=0;k<=n;k++)for(let p=0;p<=k;p++)for(let q=0;q<=k-p;q++)for(let v=k;v<=n;v++){
    const number=hist[((k*7+p)*7+q)*13+v];if(!number)continue;
    let rem=0n;for(let z=0;z<=n-v;z++)rem+=(z%2?-1n:1n)*choose(n-v,z)*factorial(n-k-z);
    estimate+=BigInt(number)*rem*(base**BigInt(n-k))*(s**BigInt(k-p-q))*(t**BigInt(p))*(w**BigInt(q));
   }
   if(estimate!==permanent(A))throw Error('direct matrix permanent '+[n,a,b,c,values]);
   checked++;
  }
 }
 return {directMatrixPermanents:checked,includesZeroBase:true,arithmetic:"BigInt"};
}
module.exports={control};if(require.main===module)console.log(JSON.stringify(control(),null,2));