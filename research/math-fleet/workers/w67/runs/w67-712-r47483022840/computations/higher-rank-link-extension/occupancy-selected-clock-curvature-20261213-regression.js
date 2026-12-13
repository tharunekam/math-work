function regression(){
const d=4n,nodes=[1n,4n,6n,8n,11n],weights=[352n,425n,196n,425n,352n];
function mul(a,b){let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c}
function power(a,n){let b=[1n];for(let i=0;i<n;i++)b=mul(b,a);return b}
function evalNum(a,n,q,N){return a.reduce((v,c,i)=>v+c*n**BigInt(i)*q**BigInt(N-i),0n)}
let cases=0,strict=0,positiveCorrection=0,pointChecks=0;
function test(classes){
 let F=[1n],H=[1n],C0=1n,C1=0n,N=0,expanded=[];
 for(let {a,b,c,e,L} of classes){
  let D=d**BigInt(e+1),f=power([a,b-a],e).map(v=>-c*v);f[0]+=D;
  let h=[D-c*a**BigInt(e),c*(a**BigInt(e)-b**BigInt(e))],cur=e>=2?c*BigInt(e*(e-1)/2)*(a-b)**2n*b**BigInt(e-2):0n;
  for(let i=0;i<L;i++){F=mul(F,f);H=mul(H,h);let x=2n*h[0]+h[1],y=2n*cur;C1=C1*x+C0*y;C0*=x;N++;expanded.push({f,h,cur})}
 }
 let fac=1n;for(let i=1;i<=F.length;i++)fac*=BigInt(i);
 let exact=F.reduce((v,c,i)=>v+c*(fac/BigInt(i+1)),0n);
 let qden=1750n*12n**BigInt(N),qnum=nodes.reduce((v,x,i)=>v+weights[i]*evalNum(H,x,12n,N),0n);
 let cden=6n*2n**BigInt(N),lo=qnum*cden+C1*qden,den=qden*cden;
 if(lo*fac>exact*den)throw Error("integral comparison");
 if(qnum*fac>exact*qden)throw Error("quadrature comparison");
 if(C1>0n)positiveCorrection++;if(lo*fac<exact*den)strict++;
 // Independently compare the local quadratic lower correction at nine rational points.
 for(let {f,h,cur} of expanded)for(let u=0n;u<=8n;u++){
   let degree=Math.max(f.length-1,2),scale=8n**BigInt(degree);
   let lhs=evalNum(f,u,8n,degree),rhs=h[0]*scale+h[1]*u*(scale/8n)+cur*u*(8n-u)*(scale/64n);
   if(lhs<rhs)throw Error("pointwise curvature");pointChecks++;
 }
 cases++;
}
let all=[];
for(let a=0n;a<=d;a++)for(let b=0n;b<=a;b++)for(let c=0n;c<=d;c++)for(let e=0;e<=5;e++)for(let L=1;L<=3;L++){let x={a,b,c,e,L};all.push(x);test([x])}
let seed=67n;function idx(){seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(all.length))}
for(let i=0;i<1800;i++)test([all[idx()],all[idx()],...(i%3===0?[all[idx()]]:[])]);
return {cases,strict,positiveCorrection,pointChecks};
}

console.log(regression());
