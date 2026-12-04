
function isq(n) {if(n<0n)return null; if(n<2n)return n; let s=BigInt(Math.floor(Math.sqrt(Number(n)))); while(s*s>n)s--;while((s+1n)*(s+1n)<=n)s++;return s*s===n?s:null;}
function allSlopes(p,q){
 const R=p*q,D=(p-1)*(q-1),S=(p+1)*(q+1),M=D*D;
 const hmax=Math.floor((M-1)/(4*R)),out=new Set();
 for(let h=1;h<=hmax;h++){
  const K=M-4*h*R, T=h*h*S*S-K*h*(h-4);
  if(!Number.isSafeInteger(T))throw Error("unsafe discriminant");
  if(T<0)continue;
  const z=Math.round(Math.sqrt(T));if(z*z!==T)continue;
  for(const numerator of [h*S+z,h*S-z])if(numerator>0&&numerator%K===0){
   const a=numerator/K;const A=BigInt(a),P=BigInt(p),Q=BigInt(q);
   const sq=isq((A+1n)*(P*A+1n)*(Q*A+1n)*(P*Q*A+1n));
   if(sq===null)throw Error("false quartic solution");
   out.add(a);
  }
 }
 return [...out].sort((a,b)=>a-b);
}
function triples(slopes,marks){
 const out=[];
 for(let i=0;i<slopes.length;i++)for(let j=i+1;j<slopes.length;j++)for(let k=j+1;k<slopes.length;k++){
  let ys=[];for(const x0 of marks){const x=BigInt(x0);const z=isq((BigInt(slopes[i])*x+1n)*(BigInt(slopes[j])*x+1n)*(BigInt(slopes[k])*x+1n));if(z===null)break;ys.push(z.toString());}
  if(ys.length===marks.length)out.push({abc:[slopes[i],slopes[j],slopes[k]],x:marks,y:ys});
 }
 return out;
}
return {allSlopes,triples};