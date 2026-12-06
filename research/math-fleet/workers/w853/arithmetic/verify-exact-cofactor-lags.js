'use strict';
function test(){
 const n=8,L=420n,s=BigInt(n),abs=x=>x<0n?-x:x;
 let cases=0;
 for(let a=0;a<5;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<7;c++)for(let d=c+1;d<8;d++){
  const R=Array.from({length:n},()=>Array(n).fill(0n));
  for(const [i,j,v] of [[a,b,1n],[b,c,-1n],[c,d,1n],[d,a,-1n]])R[i][j]=R[j][i]=v*L;
  for(let run=0;run<11;run++){
   const v=Array.from({length:n},(_,i)=>BigInt(1+(i*i+run*i+run)%7)),f=Array.from({length:n},(_,i)=>i);
   for(let i=n-1;i>1;i--){const j=1+(run*i+71)%(i);[f[i],f[j]]=[f[j],f[i]];}
   const lag=Array(n).fill(0n);let direct=0n,scalePart=0n;
   for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){
     const k=Math.abs(i-j),g=R[i][j]*s*s/BigInt(k);
     if(g*BigInt(k)!==R[i][j]*s*s)throw Error('integral test design');
     direct+=g*(BigInt(f[k])*v[i]*v[j]-BigInt(k));
     lag[k]+=g*v[i]*v[j];scalePart+=R[i][j]*s*s*(v[i]-1n)*(v[j]-1n);
   }
   let q=0n,part=0n,total=0n,abel=0n;for(let j=1;j<n;j++){
    const delta=BigInt(f[j]-j);q+=delta*delta;part+=delta;total+=part;
    if(part<0n)throw Error('negative prefix');if(j<n-1)abel+=part*(lag[j]-lag[j+1]);}
   if(part!==0n||2n*total!==q||scalePart+abel!==direct)throw Error('contraction test');cases++;
  }
 }return {exact_integer_decompositions:cases};
}
module.exports={test};
if(require.main===module)console.log(JSON.stringify(test(),null,2));
