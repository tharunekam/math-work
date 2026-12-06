'use strict';
const {verify:angular}=require('./centered-esp-uniform');
const {ceil}=require('./centered-esp-angular');
function verify(first,last) {
 if(!Number.isInteger(first)||!Number.isInteger(last)||first<1||last>169||first>last)throw Error('order range');
 const cells=[];angular(true,(lo,hi,best,S)=>cells.push({lo,hi,best,S}),Math.ceil(last/4));
 const U=1000000n,den=(384n*U)**2n,rows=[];
 const low=[[1n,1n],[0n,1n],[1n,4n],[1n,9n],[1n,64n],[5n,972n],[529n,518400n]];
 for(let n=first;n<=last;n++){
   const N=BigInt(n),top=N**N,v=[];let choose=1n;
   for(let k=0;k<=n;k++){
    let q=U;
    if(k>0&&k<n){
     const K=BigInt(k),M=N-K,ix=cells.findIndex(c=>c.lo*n<=c.S*k*(n-k)&&c.hi*n>=c.S*k*(n-k));
     if(ix<0)throw Error('uncovered s');
     const sum=BigInt(cells[ix].best);
     q=ceil(U*top*sum*sum,K**K*M**M*choose*den);
     if(k<low.length){
      const [p,d]=low[k],b=ceil(U*p*N**K,d*choose);if(b<q)q=b;
     }
    }
    v.push(Number(q));if(k<n)choose=choose*BigInt(n-k)/BigInt(k+1);
   }
   rows.push({n,squaredMillionths:v});
 }
 return {first,last,unit:Number(U),sCells:cells.length,rows};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3]))));
