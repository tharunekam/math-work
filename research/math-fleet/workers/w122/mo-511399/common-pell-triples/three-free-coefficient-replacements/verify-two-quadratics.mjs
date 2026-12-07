function verifyCoefficient(){
 const one=[1n],r=[0n,1n],K=[-9n],L=[0n,0n,9n];
 function trim(p){while(p.length>1&&!p.at(-1))p.pop();return p;}
 function scale(p,k){return trim(p.map(x=>x*k));}
 function add(p,q){return trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0n)+(q[i]||0n)));}
 function sub(p,q){return add(p,scale(q,-1n));}
 function mul(...p){return p.reduce((a,b)=>{const out=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)out[i+j]+=a[i]*b[j];return trim(out);},one);}
 const s=sub(one,r),delta=scale(s,16n),A=scale(add(K,mul(r,L)),2n);
 // k=K/delta, l=L/delta, alpha=A/(delta*s).
 const constantNumerator=scale(add(K,L),-16n);
 if(constantNumerator.join()!==scale(mul(delta,add(one,r)),9n).join())throw Error('constant coefficient');
 // Multiply the g^2 coefficient by 6*delta^2*s.
 const first=scale(mul(s,add(mul(K,K),mul(r,L,L))),-4n);
 const second=scale(mul(r,delta,s,add(K,L)),-3n);
 const third=scale(mul(A,sub(K,mul(r,L))),4n);
 const W=[27n,90n,18n,18n,90n,27n];
 if(add(add(first,second),third).join()!==scale(mul(s,W),12n).join())throw Error('quadratic coefficient');
 return {constant:'9(1+r)/8',quadraticNumerator:W.map(Number),quadraticDenominator:'128(1-r)^2'};
}
console.log(JSON.stringify(verifyCoefficient()));
