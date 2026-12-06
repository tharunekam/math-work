'use strict';
function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}


function prefixPermanents(limit){
 if(!Number.isInteger(limit)||limit<1)throw Error('positive order limit');
 const base=limit+2,encode=(r,a,b)=>(r*base+a)*base+b;
 let states=new Map([[0,1n]]),out=[1n];
 function step(pos,isRow){
   const delta=isRow?1:0,futureRows=limit-pos-1,futureCols=limit-pos-(isRow?0:1),
         x=BigInt(pos),next=new Map();
   function put(r,a,b,z){if(!z||r>futureCols||r-delta>futureRows)return;
     const key=encode(r,a,b);next.set(key,(next.get(key)||0n)+z);}
   for(const [key,z] of states){if(!z)continue;
     const b=key%base,t=(key-b)/base,a=t%base,r=(t-a)/base,c=r-(isRow?0:1);
     if(isRow){put(r+1,a+1,b,z);put(r+1,a,b,-x*z);
       if(b)put(r,a,b-1,BigInt(b)*x*z);if(c>b)put(r,a,b,BigInt(c-b)*z);}
     else{put(r,a,b+1,z);put(r,a,b,-x*z);
       if(a)put(r-1,a-1,b,BigInt(a)*x*z);if(r>a)put(r-1,a,b,BigInt(r-a)*z);}
   }states=next;
 }
 for(let i=0;i<limit;i++){step(i,true);step(i,false);out.push(states.get(0)||0n);}
 return out;
}
function interval(n,P){
 if(n<21||n>999)throw Error('outside certified scale range');
 const N=BigInt(n),A=approximate(n),T=1000000000n,unit=1000000000000n;
 let product=1n,total=0n,fac=1n;
 for(let i=0;i<n;i++){
   let row=0n;for(let j=0;j<n;j++)row+=A[i]*A[j]*BigInt(Math.abs(i-j));
   const err=row-N*N*T*T;if((err<0n?-err:err)*100000000n>N*N*T*T)throw Error('proposal residual');
   total+=row;product*=A[i];fac*=BigInt(i+1);
 }
 const denom=N**3n*T*T,up=1000001n,down=1000000n,g=200000n;
 // Uniform bound |w_i w_j/R−1|≤1/g on the certified scale box.
 if(up*up*denom*g>(g+1n)*down*down*total ||
    down*down*denom*g<(g-1n)*up*up*total)throw Error('relative scale box');
 const numerator=unit*P*product**2n*denom**N,d=N**N*fac*T**(2n*N)*total**N;
 const lower=numerator/d,upper=(numerator*g*g+d*(g*g-N)-1n)/(d*(g*g-N));
 return {order:n,permanent:String(P),units:String(unit),normalizedLower:String(lower),normalizedUpper:String(upper)};
}
function verify(first,last){const all=prefixPermanents(last),rows=[];for(let n=first;n<=last;n++)rows.push(interval(n,all[n]));return rows;}
module.exports={prefixPermanents,interval,verify};
if(require.main===module)console.log(JSON.stringify(verify(+process.argv[2],+process.argv[3]),null,2));
