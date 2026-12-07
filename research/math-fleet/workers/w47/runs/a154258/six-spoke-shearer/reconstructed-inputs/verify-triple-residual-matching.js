"use strict";
const {primitiveLucas}=require("./verify-primitive-progression.js");
function lucasTraceAt(w,D,C,second){
 const u=(5n*w*w+2n)%C;
 if(!second){let a=2n,b=u;for(const bit of D.toString(2)){const v=(a*b-u)%C;if(bit==="0"){a=(a*a-2n)%C;b=v;}else{a=v;b=(b*b-2n)%C;}}return (a+1n+C)%C;}
 let a=0n,b=1n;for(const bit of D.toString(2)){const t=a*a%C,x=(t*u+2n*a*b)%C,y=(b*b-t)%C;
  if(bit==="1"){a=(x*u+y)%C;b=-x;}else{a=x;b=y;}}return ((a*u+2n*b+1n)%C+C)%C;
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function tripleSetup(S){
 const D=S.reduce((a,b)=>a*b,1),C=primitiveLucas(S,3),fib=[0n,1n],A=[];
 for(let i=2;i<=6*D+6;i++)fib.push((fib[i-2]+fib[i-1])%C);
 for(let a=0;a<D;a++)A.push(fib[6*a+2],fib[6*a+4]);
 if(new Set(A).size!==2*D)throw Error("unexpected exact ordinary coincidence");
 return {D,C,A,fib};
}
function tripleMatching(setup,S,F,phase,goal,begin,end,dual){
 const {D,C,A,fib}=setup,d=F.reduce((a,b)=>a*b,1),m=D/d,setA=new Set(A),ord=dual?A.slice().reverse():A;
 if(!Number.isInteger(m)||begin<0||end>m||begin>=end||goal<1||2*goal>d)throw Error("invalid matching slice");
 const zs=Array.from({length:D},(_,b)=>fib[6*b+phase]**2n%C),rows=[];
 for(let c=begin;c<end;c++){
  const edges=[],bad=[];let product=1n;
  for(let j=0;j+1<d&&edges.length<goal;j+=2){const b=c+j*m,b2=b+m,shift=(zs[b]-zs[b2]+C)%C;
   if(A.some(a=>setA.has((a+shift)%C)))continue;
   let p=1n;for(const a of ord)p=p*lucasTraceAt(a+shift,D,C,dual)%C;const g=gcd(C,p);
   if(g!==1n){bad.push([b,b2,String(g)]);continue;}edges.push([b,b2]);product=product*p%C;
  }
  if(gcd(C,product)!==1n)throw Error("nonunit batch");
  rows.push({class:c,cap:d-edges.length,edges,bad,product:String(product)});
 }
 return {support:S,free:F,mode:3,phase,goal,begin,end,fixed_classes:m,modulus:String(C),rows};
}
module.exports={lucasTraceAt,tripleSetup,tripleMatching};
if(require.main===module){const fs=require("node:fs"),path=require("node:path");for(const file of process.argv.slice(2)){
 const z=JSON.parse(fs.readFileSync(path.join(__dirname,file),"utf8")),state=tripleSetup(z.support);
 for(const flip of [false,true]){const r=tripleMatching(state,z.support,z.free,z.phase,z.goal,z.begin,z.end,flip);if(JSON.stringify(z)!==JSON.stringify(r))throw Error("matching replay");}
 console.log(file,z.rows.map(v=>v.cap));}}
