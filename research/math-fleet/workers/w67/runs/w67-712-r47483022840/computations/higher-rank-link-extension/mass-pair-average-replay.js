// Run with node. All arithmetic uses BigInt.
function replay() {
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const pow=(a,b)=>a**BigInt(b);
 const gcd=(a,b)=>{while(b!==0n){let t=a%b;a=b;b=t}return a<0n?-a:a};
 const fraction=(a,b)=>{const g=gcd(a,b);return `${a/g}/${b/g}`};
 const partitions=(r,m=r)=>r===0?[[]]:Array.from({length:Math.min(r,m)},(_,i)=>i+1).flatMap(a=>partitions(r-a,a).map(t=>[a,...t]));
 const direct=(a,p,q,r)=>{
  let s=0n;for(let i=0;i<a.length;i++)for(let j=0;j<a.length;j++)if(i!==j)s+=pow(q+p,a[i])*pow(q-p,a[j])*pow(q,r-a[i]-a[j]);
  return s;
 };
 const factor=(a,p,q,r)=>{
  let A=0n,B=0n,C=0n;for(const x of a){A+=pow(q+p,x)*pow(q,r-x);B+=pow(q-p,x)*pow(q,r-x);C+=pow(q*q-p*p,x)*pow(q,2*r-2*x)}
  const z=A*B-C;assert(z%pow(q,r)===0n,"integral factor");return z/pow(q,r);
 };
 let cases=0,orderedPairs=0,strictCases=0;
 for(let r=3;r<=12;r++)for(let n=r+1;n<=r+4;n++)for(const lambda of partitions(r))for(const [p,q] of [[1n,2n],[1n,3n],[1n,7n],[1n,135n],[3n,11n]]){
   const a=lambda.concat(Array(n-lambda.length).fill(0));const f=direct(a,p,q,r);assert(f===factor(a,p,q,r),"factor identity");const lower=BigInt(n*(n-1))*pow(q,r)-BigInt(r*(r-1))*p*p*pow(q,r-2);
   assert(f>=lower,"uniform quadratic bound");if(f>lower)strictCases++;
   cases++;orderedPairs+=n*(n-1);
 }
 const r=6,n=10,p=1n,q=135n;
 const terms=[[[1,1,1,1,1,1],151200n*27n],[[2,1,1,1,1],306000n*27n],[[3,1,1,1],75600n*27n],[[4,1,1],9600n*27n],[[2,2,1,1],6560n*27n],[[2,2,2],80n*27n],[[3,2,1],17940n],[[3,3],80n]];
 const den=27n*90n*pow(q,r);
 const parts=terms.map(([a,c])=>{let full=a.concat(Array(n-a.length).fill(0));let d=direct(full,p,q,r);assert(d===factor(full,p,q,r),"example factor");return {pattern:a,coefficient:fraction(c,27n),averageMultiplier:fraction(d,90n*pow(q,r)),numeratorScaled:(c*d).toString()}});
 const F=parts.reduce((s,t)=>s+BigInt(t.numeratorScaled),0n);
 const N=F-720n*(q-p)*den/q;
 const D=pow(BigInt(n),r)*pow(q,r)-BigInt(n-2)*pow(q,r)-pow(q+p,r)-pow(q-p,r);
 const poly=14822660n*9n*pow(q,6)+720n*243n*p*pow(q,5)-3926260n*3n*p*p*pow(q,4)-378704n*3n*pow(p,4)*pow(q,2)-16n*pow(p,6);
 assert(N*243n*pow(q,6)===poly*den,"explicit polynomial");
 const N0=terms.reduce((s,[a,c])=>s+c,0n)-720n*27n;
 assert(N0===14822660n,"old numerator");
 const A=N*pow(q,r),B=den*D,oldA=1482266n,oldB=2699973n;
 assert(A*oldB>oldA*B,"strict improvement");
 return {status:"passed",method:"exact BigInt enumeration, executed in this run; no Lean verdict",ranks:[3,12],caseCount:cases,orderedPairEvaluations:orderedPairs,strictQuadraticCases:strictCases,example:{r,n,epsilon:"1/135",parts,oldBound:fraction(oldA,oldB),newBound:fraction(A,B),gain:fraction(A*oldB-oldA*B,B*oldB),polynomialChecked:true}};
}
console.log(JSON.stringify(replay(),null,2));
