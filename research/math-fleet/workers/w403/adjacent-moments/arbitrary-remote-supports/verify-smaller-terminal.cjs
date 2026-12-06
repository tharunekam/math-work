'use strict';
function mod3(x){return ((x%3)+3)%3;}
function moment(d,plus,minus){
 const sum=mod3(plus-minus), size=mod3(plus+minus);
 switch (mod3(d)) {
   case 0: return 1;
   case 1: return mod3(1+sum+sum*sum-size);
   case 2: return mod3(1-sum);
 }
}
function odd(x){while(x%2n===0n)x/=2n;return x;}
function replay(){
 let orderPairs=0, residuePairs=0, compatible=0, equalCount=0;
 for(let A=4;A<=128;A++){
   const K=1n<<BigInt(A);
   let f=1;
   for(let g=1;g<=96;g++){
     f=mod3(f*Number(odd(K+BigInt(g-1))%3n));
     if(g===1)continue;
     orderPairs++;
     for(let u=0;u<3;u++)for(let v=0;v<3;v++){
       if(moment(1,u,v)!==1)continue;
       for(let h=0;h<3;h++)for(let j=0;j<3;j++){
         residuePairs++;
         if(moment(Number(K%3n),u,v)!==mod3(f*moment(Number((K+BigInt(g))%3n),h,j)))continue;
         compatible++;
         if(A%2!==1||moment(2,u,v)!==0||mod3(u-v)!==1||mod3(u+v)!==2)
           throw Error('smaller ordinary residue');
         if(g!==2)continue;
         const k=K-1n;
         const left=mod3(Number((1n<<BigInt(A-1))%3n)*moment(Number(k%3n),u,v));
         const right=mod3(Number((k*K/2n)%3n)*moment(Number((k+2n)%3n),h,j));
         if(left!==1||right!==1)throw Error('top-minus-minimum factors');
         equalCount++;
       }
     }
   }
 }
 return {orderPairs,residuePairs,compatible,equalCount};
}
module.exports={replay};
if(require.main===module)console.log(JSON.stringify(replay(),null,2));
