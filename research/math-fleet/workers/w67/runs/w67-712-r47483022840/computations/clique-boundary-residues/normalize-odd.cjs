function choose(n,k) {
  if(k<0||k>n)return 0n
  let v=1n
  for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i)
  return v
}
function check() {
  let samples=0, parameters=0
  for(let r=3;r<=25;r+=2)for(let n=r+2;n<=r+36;n++){
    const R=BigInt(r), A=choose(n,r-1), C=choose(n,r), Q=choose(n,r+2)
    const D=BigInt(n-r+1), t=D-1n, K=D-2n, u=choose(n-r,2)
    if(R*C!==A*D||2n*u!==t*K||Q*(R+1n)*(R+2n)!==C*t*K)throw Error('binomial identity')
    for(const e of new Set([0n,1n,C/4n,C/2n,5n*C/9n,2n*C/3n,C-1n,C])){
      const lhs=A*(K*e*t+2n*e*u)
      const rhs=K*(R*e)*(A*D-R*e)+A*Q*R*(R+1n)
      const residual=D*(R*(R+2n)*e*e-(R+2n)*(R-2n)*e*C-R*C*C)
      const error=2n*(R+2n)*e*C-R*C*C
      if((rhs-lhs)*(R+2n)*C!==A*K*(error-residual))throw Error('finite normalization')
      samples++
    }
    parameters++
  }
  return {ranks:[3,5,7,9,11,13,15,17,19,21,23,25],parameters,samples,
    exact_integer_identity:true}
}

console.log(JSON.stringify(check(),null,2));
