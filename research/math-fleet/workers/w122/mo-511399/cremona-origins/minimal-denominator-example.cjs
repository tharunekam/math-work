function verifyExample(){
 const a=1n,b=60n,c=124n,n=40n,y=22099n;
 if((1n+a*n)*(1n+b*n)*(1n+c*n)!==y*y)throw Error('Example square');
 // Y'=2Y+X on the generalized equation. V=32Y' and U=16X+4.
 const f=t=>(t+a*b)*(t+a*c)*(t+b*c);
 const b2=1909n,b4=11230n,b6=59552n;
 for(const x of [-1n,0n,1n,2n]){
   if(f(16n*x+4n)!==1024n*(4n*x**3n+b2*x*x+2n*b4*x+b6))throw Error('Curve transformation');
 }
 if((b2*b2-24n*b4)%2n!==1n || 4n*(a*b*c*n-4n)!==16n*74399n)throw Error('Local minimality and denominator');
 return {abc:[1,60,124],input:40,root:22099,minimalAbscissa:'74399/4'};
}
module.exports={verifyExample};
if(require.main===module)console.log(verifyExample());
