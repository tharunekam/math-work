// Exact cyclotomic coefficient arithmetic and univariate polynomial elimination.
// No extraction of floating-point roots and no division by unknown parameters.
export function verify(m) {
 const factorsPhi=new Map();function cyclotomic(n) {
  if(factorsPhi.has(n))return factorsPhi.get(n);
  let v=Array(n+1).fill(0n);v[n]=1n;v[0]=-1n;
  for(let j=1;j<n;j++)if(n%j===0){let div=cyclotomic(j),out=Array(v.length-div.length+1).fill(0n);
   for(let i=out.length-1;i>=0;i--){out[i]=v[i+div.length-1];for(let k=0;k<div.length;k++)v[i+k]-=out[i]*div[k];}
   if(v.some(a=>a!==0n))throw Error("cyclotomic polynomial division failed");v=out;}
  factorsPhi.set(n,v);return v;
 }
 const M=cyclotomic(m),d=M.length-1,zero=Array(d).fill(0n);
 const K=(x=[])=>{let a=Array(Math.max(d,x.length)).fill(0n);x.forEach((b,i)=>a[i]=BigInt(b));for(let i=a.length-1;i>=d;i--){let b=a[i];for(let j=0;j<d;j++)a[i-d+j]-=b*M[j];}return a.slice(0,d);};
 const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),scale=(a,n)=>a.map(z=>z*BigInt(n));
 const nonzero=a=>a.some(x=>x!==0n),one=K([1]),z=K([0,1]);
 const mult=(a,b)=>{let p=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)if(a[i])for(let j=0;j<d;j++)if(b[j])p[i+j]+=a[i]*b[j];return K(p);};
 const zz=[one];for(let i=1;i<m;i++)zz.push(mult(zz[i-1],z));const Z=i=>zz[(i%m+m)%m];
 const key=a=>a.join(",");
 const labels=[];for(let e=1;e<=Math.floor(m/2);e++)labels.push(sub(sub(scale(one,2),Z(e)),Z(-e)));
 const unique=new Map;let tried=0,valid=0;
 for(let i=1;i<m;i++)for(let j=i+1;j<m;j++){
   const A=sub(one,Z(-i)),B=sub(one,Z(i)),C=sub(one,Z(-j)),E=sub(one,Z(j));
   const D=sub(mult(A,E),mult(B,C)),D2=mult(D,D);
   if(!nonzero(D))throw Error("singular distinct cyclic triple");
   const target=labels.map(l=>mult(D2,l));
   for(let a=0;a<labels.length;a++)for(let b=0;b<labels.length;b++)for(let c=0;c<labels.length;c++){
     tried++;const bj=sub(labels[b],labels[a]),cj=sub(labels[c],labels[a]),X=sub(mult(bj,E),mult(cj,B)),Y=sub(mult(cj,A),mult(bj,C));
     if(!nonzero(X)||!nonzero(sub(mult(X,Y),D2)))continue;
     const full=t=>mult(sub(X,mult(D,Z(t))),sub(Y,mult(D,Z(-t))));
     if(nonzero(sub(full(0),target[a])))continue;
     if(nonzero(sub(full(i),target[b]))||nonzero(sub(full(j),target[c])))throw Error("wrong anchored linear system");
     valid++;let bits=0n;for(let t=0;t<m;t++)if(target.some(k=>!nonzero(sub(full(t),k))))bits|=1n<<BigInt(t);
     unique.set(bits.toString(),bits);
   }
 }
 const pop=x=>x.toString(2).replace(/0/g,"").length;
 const best=Math.max(2,...Array.from(unique.values(),pop));
 return {m,anchor_assignments:tried,actual_witnesses:valid,distinct_masks_with_three_or_more_hits:unique.size,max_internal_hits:best,max_masks:[...unique.values()].filter(x=>pop(x)===best).map(String).sort(),all_masks:[...unique.keys()].sort()};
}
