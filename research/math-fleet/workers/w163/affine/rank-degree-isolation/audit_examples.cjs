function auditExamples(){
 const V=(n,d)=>{let c=1,v=1;for(let i=1;i<=Math.min(n,d);i++){c=c*(n-i+1)/i;v+=c}return Math.round(v)};
 const check=(b,s)=>{if(!b)throw Error(s)};
 let m=10,N=1<<m,k=4,d0=1,d1=3,s=k-1,b=s-1;
 const newD=V(m,d0*(s-1)*(s-2)/2+d1*(s-1)+b),oldD=V(m,d1*s*(s-1)/2+b);
 check(newD===1023&&oldD===1024,"strict nonvacuous example");
 const bit=(x,i)=>(x>>i)&1;
 // One genuinely cubic polynomial in each row, with a linear Plucker label.
 const f=x=>bit(x,2)&bit(x,3)&bit(x,4);
 const h=x=>bit(x,5)&bit(x,6)&bit(x,7);
 const g=(x,y)=>(f(x)&h(y))^(f(y)&h(x));
 const c=(a,b,x)=>(bit(a^b,0)&bit(a^x,1))^(bit(a^b,1)&bit(a^x,0))^g(a,b)^g(a,x)^g(b,x);
 let anchors=0,triples=0,bad=0;
 for(let z=0;z<N;z++){
  const A=[z],S=new Set([z]);
  for(let x=0;x<N&&A.length<k;x++){
   if(S.has(x))continue;
   let ok=true;
   for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){triples++;if(c(A[i],A[j],x))ok=false}
   if(ok){A.push(x);for(const y of [...S])S.add(y^x^z)}
  }
  if(A.length<k)bad++;
  anchors++;
 }
 check(bad<=newD,"anchor bound");
 return {m,k,newD,oldD,anchors,triples,bad}
}
console.log(JSON.stringify(auditExamples()));
