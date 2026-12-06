"use strict";
function enumerate(maxU=7,maxL=512){
 const rows=[];
 for(let u=1n;u<=BigInt(maxU);u++){
   let solutions=0,positiveNonsquare=0,positiveSquare=0,negative=0,largestL=0;
   const examples=[];
   for(let L=1n;L<=BigInt(maxL);L++){
     const N=(u*L)**4n+1n;
     for(let a=1n;a<=u*u*L;a++){
       const p=1n+L*a;
       if(N%p)continue;
       const q=N/p;
       if(q<p||(q-1n)%L)continue;
       const b=(q-1n)/L;
       if(!b)continue;
       if((a+b)%L||(a**4n+u**4n)%p)throw Error("shift arithmetic");
       const H=(a+b)/L,disc=H*H-4n*u**4n,x=2n*a-H*L;
       if(x*x-disc*L*L!==4n*H||disc===0n)throw Error("norm identity");
       solutions++;largestL=Number(L);
       if(disc<0n)negative++;else{
         const d=BigInt(Math.floor(Math.sqrt(Number(disc))));
         if(d*d===disc)positiveSquare++;else positiveNonsquare++;
       }
       if(examples.length<5)examples.push([Number(L),Number(a),Number(b),Number(H)]);
     }
   }
   rows.push({u:Number(u),solutions,largestL,positiveNonsquare,positiveSquare,negative,examples});
 }
 return {maxU,maxL,rows};
}
module.exports={enumerate};
if(require.main===module)console.log(JSON.stringify(enumerate(),null,2));
