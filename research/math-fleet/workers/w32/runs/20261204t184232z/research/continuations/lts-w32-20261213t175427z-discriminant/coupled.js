const result = (function experiment(){
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){let t=a%b;a=b;b=t}return a};
 const factor=n=>{let out=[];for(let d=2;d*d<=n;d++){if(n%d===0){let e=0;while(n%d===0){n/=d;e++}out.push([d,e])}}if(n>1)out.push([n,1]);return out};
 const check=(b,msg)=>{if(!b)throw Error(msg)};
 const result=[];
 for(const q of [8,12,16,24,32,48])for(const h of [2,4,6])if(h<q)for(const mode of ["primitive","split_content"]){
  const hgt=Math.floor(Math.sqrt(q**3));let a=1;if(mode==="split_content")for(const p of [5,13,17,29,37])if(a*p<=hgt)a*=p;
  let b=hgt+hgt%2,P,fs;while(true){P=a*a+b*b;fs=factor(P);if(gcd(a,b)===1&&P>2*(q-1)**2&&fs.length>=2&&fs.every(([p,e])=>p%4===1&&e===1))break;b+=2}
  const l=q-h+1,n=l*l*h*h/2;const emb=(x,y,e,f)=>[2*a*x+a*e+b*f,2*a*y+a*f-b*e];const A=[],B=[],points=new Set();
  for(let x=0;x<l;x++)for(let y=0;y<l;y++)for(let e=0;e<h;e++)for(let f=0;f<h;f++){const z=emb(x,y,e,f);points.add(z.join(","));((e+f)%2?B:A).push(z)}
  check(A.length===n&&B.length===n&&points.size===2*n,"point injection");
  // Generate actual difference words by difference of the two independent base/offset intervals.
  const V=new Set(),S=new Set();let word_count=0,g=0;
  for(let x=1-l;x<l;x++)for(let y=1-l;y<l;y++)for(let e=1-h;e<h;e++)for(let f=1-h;f<h;f++)if((e+f)%2!==0){const [u,v]=emb(x,y,e,f),L=u*u+v*v;check(Number.isSafeInteger(L)&&L>0,"exact norm");V.add(u+","+v);S.add(L);word_count++;g=gcd(g,L)}
  check(g===1&&S.has(P)&&S.has((3*a)**2+b*b)&&gcd(P,(3*a)**2+b*b)===1,"primitive");
  const side=l*h,G=new Set();for(let x=1-side;x<side;x++)for(let y=1-side;y<side;y++)if((x+y)%2!==0)G.add(x*x+y*y);
  const direct=q<=12;if(direct){let R=new Set();for(const [x,y] of A)for(const [u,v] of B)R.add((x-u)**2+(y-v)**2);check(R.size===S.size&&[...R].every(x=>S.has(x)),"full edges")}
  const [cx,cy]=emb(l-1,l-1,h-1,h-1);let radius4=0;for(const [x,y] of [...A,...B])radius4=Math.max(radius4,(2*x-cx)**2+(2*y-cy)**2);
  result.push({q,h,mode,a,b,P,prime_factors:fs.map(x=>x[0]),n,word_count,V:V.size,K:S.size,gridK:G.size,radius4,subperiod:radius4<4*P*P,content_primes:factor(a).map(x=>x[0]),direct});
 }
 return result;
})();
console.log(JSON.stringify(result));
