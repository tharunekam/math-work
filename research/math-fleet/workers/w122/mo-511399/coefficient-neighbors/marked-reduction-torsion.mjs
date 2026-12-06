// Doubling on any quadratic twist, in the x-coordinate with roots 0,-A,-B.
function double(A,B,num,den) {
  return [
    (num*num-A*B*den*den)**2n,
    4n*den*num*(num+A*den)*(num+B*den),
  ];
}

let checked=0;
for(let A=1n; A*(A+1n)<81n; A++) {
  for(let B=A+1n; A*B<81n; B++) {
    const N=A*B, [w,d]=double(A,B,N,1n);
    const n=(N-1n)**2n, m=4n*(A+1n)*(B+1n);
    if(w*m!==d*n || w<=0n) throw Error('First doubling');
    const [v,e]=double(A,B,w,d);
    if(v===0n || v*d===e*w) throw Error('Order eight or order three/six');
    if(n*n===N*m*m || 3n*n**4n+4n*(A+B)*n**3n*m+
        6n*N*n*n*m*m===N*N*m**4n) throw Error('Division-polynomial check');
    checked++;
  }
}
if(checked!==180) throw Error('Small pair count');
console.log(JSON.stringify({checked,exceptional:0}));
