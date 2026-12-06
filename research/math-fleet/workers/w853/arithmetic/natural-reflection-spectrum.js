'use strict';
// Exact coefficients of per(2D) when the reflection-odd part is multiplied by t.
function spectrum(n,degree){
 if(!Number.isInteger(n)||n<1||!Number.isInteger(degree)||degree<0||degree>n)throw Error('invalid dimensions');
 const sites=Array.from({length:n},(_,i)=>{const x=2*i-n+1;return {h:BigInt(Math.abs(x)),s:BigInt(Math.sign(x))};})
    .sort((a,b)=>a.h<b.h?-1:a.h>b.h?1:0);
 const base=degree+1,encode=(r,a,b,k)=>((r*base+a)*base+b)*base+k;
 let states=new Map([[0,1n]]);
 function step(i,row){
   const h=sites[i].h,s=sites[i].s,pre=row?0:1,post=row?1:0,next=new Map();
   function put(r,a,b,k,z){
     if(!z||k>degree||r>n-i-(row?0:1)||r-post>n-1-i)return;
     const key=encode(r,a,b,k);next.set(key,(next.get(key)||0n)+z);
   }
   for(const [key,z] of states)if(z){
    let t=key,k=t%base;t=(t-k)/base;const b=t%base;t=(t-b)/base;const a=t%base,r=(t-a)/base,c=r-pre;
    if(row){
      put(r+1,a,b,k,z);if(k<degree)put(r+1,a+1,b,k+1,s*h*z);
      if(c>b)put(r,a,b,k,BigInt(c-b)*h*z);if(b)put(r,a,b-1,k,-BigInt(b)*s*z);
    }else{
      put(r,a,b,k,z);if(k<degree)put(r,a,b+1,k+1,s*h*z);
      if(r>a)put(r-1,a,b,k,BigInt(r-a)*h*z);if(a)put(r-1,a-1,b,k,-BigInt(a)*s*z);
    }
   }states=next;
 }
 for(let i=0;i<n;i++){step(i,true);step(i,false);}
 const terms=Array.from({length:degree+1},(_,i)=>states.get(i)||0n);
 if(terms.some((v,i)=>i%2?v!==0n:v<0n))throw Error('odd-degree or sign failure');
 return terms;
}
function summarize(data,n,degree){
 const reference=data.rows.find(r=>r.order===n);if(!reference)throw Error('missing exact reference');
 const total=(2n**BigInt(n))*BigInt(reference.permanent),coef=spectrum(n,degree),scale=1000000000000n;
 let sum=0n;const kept=[];for(let i=0;i<=degree;i+=2){sum+=coef[i];kept.push({degree:i,term:String(coef[i]),
      normalizedLower:String(sum*BigInt(reference.normalizedLower)/total),normalizedUpper:String((sum*BigInt(reference.normalizedUpper)+total-1n)/total)});}
 if(sum>total)throw Error('truncation exceeds full natural permanent');
 return {order:n,units:String(scale),integerTotal:String(total),cumulative:kept,remainingFractionUpper:String(((total-sum)*scale+total-1n)/total)};
}
module.exports={spectrum,summarize};
if(require.main===module){const f=require('./natural-normalized-21-169.json'),a=+process.argv[2],b=+(process.argv[3]||a),d=+(process.argv[4]||8);
 const rows=[];for(let n=a;n<=b;n++)rows.push(summarize(f,n,d));console.log(JSON.stringify(rows,null,2));}
