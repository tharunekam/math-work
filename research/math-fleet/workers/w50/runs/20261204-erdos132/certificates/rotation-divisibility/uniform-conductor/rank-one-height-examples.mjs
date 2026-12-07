function gapExamples(){
  function gcd(a,b){return b?gcd(b,a%b):Math.abs(a)}
  const cases=[];for(let u=1;u<=14;u++)for(let v=1;v<u;v++)if(gcd(u,v)===1){
    const c=u*u+v*v,b=2*(u*u-v*v),g=gcd(c,b),A=c/g,B=b/g,k=2*A+B;
    if(A===1||!(4*A*A>B*B)||gcd(A,B)!==1)throw Error('invalid primitive quadratic');
    // The two roots are conjugate and have modulus one.  The primitive
    // quadratic has negative discriminant, hence is irreducible over Q.
    // Each multiset subsum that vanishes must be an integral polynomial
    // multiple of that quadratic and bounded by its coefficient counts.
    const X=u*u-v*v,Y=2*u*v;
    if(A*(X*X-Y*Y)-B*X*c+A*c*c!==0||2*A*X*Y-B*Y*c!==0)throw Error('quadratic identity');
    if(A>(k-1)**2)throw Error('gap height comparison');
    for(const e of [1,2,3,5,8,13]){
      // For beta^e=alpha, h(beta)=log(A)/(2e).  Compare using integers.
      cases.push({u,v,rootDegree:e,terms:k,heightNumerator:A,distinctExponents:[0,e,2*e]});
    }
  }
  return {quadratics:cases.length/6,stretchedIdentities:cases.length,largestGap:Math.max(...cases.map(x=>x.rootDegree)),examples:cases.filter((v,i)=>i<6||i===cases.length-1)};
}
console.log(JSON.stringify(gapExamples(),null,2));
