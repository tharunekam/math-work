function checkBranchDivisors(){
 let cases=0,orbitChecks=0;
 for(let H=1n;H<=160n;H++)for(let L=H+1n;L<=15n*H;L++){
  const w=L-H,x=L+H,k=w*x-H;
  const rootNumerator=(den)=>4n*H*k*(H*k-L*den)+(H+1n)*H*den*den;
  const plus=rootNumerator(H*w),minus=rootNumerator(H*x);
  if(plus<=0n||minus===0n)throw Error('Coincident branch points');
  const identity=H*(3n*x+2n)**2n-x*x*(4n*x+3n);
  if(minus!==identity*H**3n)throw Error('Resultant identity');
  cases++;
 }
 for(let l=2n;l<=20n;l++)for(let h=1n;h<=50n;h++){
  const N=2n*h+1n;let S=l,D=-1n;
  for(let j=-1;j<=9;j++){
   const t=S+l,K=(l*l-1n)*h-1n;
   if((h+1n)*D*D!==h*t*t-2n*l*h*t+h+1n)throw Error('Pell quotient');
   if((h+1n)*D*D-h*S*S!==-K)throw Error('Norm');
   const a=1n+(l-1n)*h*(S-l-2n)/2n,b=1n+(l+1n)*h*(S-l+2n)/2n;
   if(2n*a!==(l-1n)*h*t-2n*K||2n*b!==(l+1n)*h*t-2n*K)throw Error('Linear quotient');
   [S,D]=[N*S+2n*(h+1n)*D,2n*h*S+N*D];orbitChecks++;
  }
 }
 return {rationalParameterChecks:cases,orbitChecks};
}
console.log(checkBranchDivisors());
