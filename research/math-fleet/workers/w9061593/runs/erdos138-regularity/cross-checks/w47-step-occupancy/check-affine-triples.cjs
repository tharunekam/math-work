"use strict";
function check(N) {
  const fib = [0n,1n], rows = [[1n,0n],[0n,1n]];
  for (let i=2; i<=N; i++) {
    fib.push(fib[i-1]+fib[i-2]);
    rows.push([rows[i-1][0]+rows[i-2][0],rows[i-1][1]+rows[i-2][1]]);
  }
  let triples=0, collinear=0;
  for (let i=0;i<=N;i++) for (let j=i+1;j<=N;j++) for (let k=j+1;k<=N;k++) {
    const x=rows[i],y=rows[j],z=rows[k],a=j-i,c=k-j;
    const det=(y[0]-x[0])*(z[1]-x[1])-(y[1]-x[1])*(z[0]-x[0]);
    const rhs=(i%2?-1n:1n)*((a%2?-1n:1n)*fib[c]-fib[a+c]+fib[a]);
    if (det!==rhs || (det===0n)!==(a===2&&c===1)) throw Error("incorrect determinant");
    triples++;
    if (!det) collinear++;
  }
  return {maximumIndex:N,triples,collinear};
}
console.log(JSON.stringify(check(112),null,2));
