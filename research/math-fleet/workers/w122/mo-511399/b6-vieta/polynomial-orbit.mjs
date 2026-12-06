import {pathToFileURL} from 'node:url';
const trim=p=>{let q=[...p];while(q.length>1&&q.at(-1)===0n)q.pop();return q;};
const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n)));
const minus=(a,b)=>add(a,b.map(x=>-x));
const mul=(a,b)=>{const r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return trim(r);};
const val=(p,q)=>p.reduceRight((z,t)=>z*q+t,0n);
function polynomialOrbit(){
 const keys=new Set,queue=[[[0n],[1n,6n]],[[3n],[2n]],[[6n],[1n]]],points=new Map;
 for(let i=0;i<queue.length;i++){
   const [x,n]=queue[i],key=x.join(',')+';'+n.join(',');if(keys.has(key))continue;keys.add(key);
   if(keys.size>100)throw Error('Nonterminating polynomial orbit');
   points.set(x.join(','),x);
   queue.push([x,minus(add(mul([-1n,-3n,6n],x),[6n,12n]),n)]);
   if(n[0]===1n)queue.push([minus(minus(add(mul([-3n,6n],n),[13n]),n.length===1?[0n]:n.slice(1)),x),n]);
 }
 return {points:[...points.values()],states:keys.size};
}
const q=[1n,4n],B=[0n,1n],C=[8n,105n,432n,576n],one=[1n];
const composition=(f,v)=>f.reduceRight((p,k)=>add(mul(p,v),[k]),[0n]);
function verifyOrbit(){
 const keys=new Set,queue=[[[0n],[1n,6n]],[[3n],[2n]],[[6n],[1n]]],proofs=new Map;
 for(let i=0;i<queue.length;i++){
   const [x,n]=queue[i],key=x.join(',')+';'+n.join(',');if(keys.has(key))continue;keys.add(key);
   if(keys.size>100)throw Error('Unexpected polynomial orbit size');
   const X=composition(x,q),N=composition(n,q);
   const A=add(mul([0n,9n,24n],X),[0n,12n]),H=add(add(mul([2n],A),X),[9n]);
   const twiceY=minus(H,N);if(twiceY.some(v=>v%2n))throw Error('Nonintegral polynomial root');
   const Y=twiceY.map(v=>v/2n);
   const F=mul(add(mul(B,X),one),add(mul(C,X),one));
   if(mul(Y,Y).join()!==F.join())throw Error('Polynomial does not give a square');
   proofs.set(x.join(','),{xInQ:x.map(String),xInB:X.map(String),yInB:Y.map(String)});
   queue.push([x,minus(add(mul([-1n,-3n,6n],x),[6n,12n]),n)]);
   if(n[0]===1n)queue.push([minus(minus(add(mul([-3n,6n],n),[13n]),n.length===1?[0n]:n.slice(1)),x),n]);
 }
 return {states:keys.size,points:[...proofs.values()]};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const result=verifyOrbit(),independent=polynomialOrbit();
 if(result.states!==18||result.points.length!==9||independent.points.length!==9)throw Error('Polynomial orbit mismatch');
 console.log(JSON.stringify(result));
}
