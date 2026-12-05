function checkL1(N) {
  let n=0,l=0,oneClass=0,balanced=0;
  for(let i=0;i<=N;i++)for(let j=0;j<=N-i;j++)
  for(let k=0;k<=N-i-j;k++)for(let h=0;h<=N-i-j-k;h++){
    const a=[i,j,k,h,N-i-j-k-h], pair=a.map((v,t)=>v+a[(t+2)%5]);
    const L=a.reduce((r,v)=>r+Math.abs(5*v-N),0); // 5*N times class L1
    const E=Math.max(...pair.map(s=>5*s-2*N)); // 5*N times e
    const M=Math.max(0,Math.min(...pair.map((s,t)=>(N-2*s)*Math.min(a[t],a[(t+2)%5])))); // 2*N^2 times minimum
    if(L>8*N||L<0||E<0||L>12*E)throw Error('Distance estimate');
    if(200*M+L*N>8*N*N)throw Error('Global linear stability');
    const uniform=a.every(v=>5*v===N), point=a.some(v=>v===N);
    if((200*M+L*N===8*N*N)!==(uniform||point))throw Error('Equality set');
    if(uniform)balanced++;
    if(point)oneClass++;
    if(2*Math.max(...pair)<N){
      l++;
      if(50*M > 2*N*N - 3*N*E - 2*E*E)throw Error('Independent-pair upper bound');
      if(18000*M>720*N*N-90*L*N-5*L*L)throw Error('Light L1 square deficit');
      if(L>=6*N)throw Error('Light radius');
    }
    n++;
  }
  return {denominator:N,distributions:n,strictlyLight:l,sharpPointClasses:oneClass,balanced};
}
const observed=[23,30,40].map(checkL1);
const expected=[{"denominator":23,"distributions":17550,"strictlyLight":715,"sharpPointClasses":5,"balanced":0},{"denominator":30,"distributions":46376,"strictlyLight":1001,"sharpPointClasses":5,"balanced":1},{"denominator":40,"distributions":135751,"strictlyLight":3876,"sharpPointClasses":5,"balanced":1}];
if(JSON.stringify(expected)!==JSON.stringify(observed))throw Error("changed grid results");
console.log(JSON.stringify(observed));
