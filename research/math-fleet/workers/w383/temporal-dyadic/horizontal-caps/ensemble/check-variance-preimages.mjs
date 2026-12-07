/** Count the white middle bit among the equally likely preimages of a
 * centered vacant interval. The inverse choices are its two eastern bits.
 * rightEdge[j][k] restricts to rows with k-1 white cells to the right of
 * their easternmost black bit, for the finite initial edge correction.
 */
function windowCounts(h) {
  if(h<1 || h>13)throw Error("exact JS row capacity exceeded");
  const m=2*h-1,pow=Array.from({length:52},(_,i)=>2**i);
  const totals=Array(h).fill(0), whites=Array(h).fill(0);
  const rightEdge=Array.from({length:h},(_,j)=>Array.from({length:2*j+1},()=>[0,0]));
  function walk(y,len,j){
    if(j===h-1)return;
    const k=j+1;
    for(let r=0;r<4;r++){
      let row=r*pow[len], state=r;
      for(let i=len-1;i>=0;i--){
        const left=(Math.floor(y/pow[i])&1)^Number(state!==0);
        row+=left*pow[i];state=left+2*(state&1);
      }
      const w=1-(Math.floor(row/pow[h-1+k])&1);
      totals[k]++;whites[k]+=w;
      const hi=Math.floor(row/4294967296);
      const top=hi?63-Math.clz32(hi):31-Math.clz32(row);
      const fixed=len+2-top;
      // With total word length len+2 and top bit indexed from zero,
      // its prescribed suffix has length len+2-top (one black, then whites).
      if(row && fixed<=2*k) {
        rightEdge[k][fixed][0]++;
        rightEdge[k][fixed][1]+=w;
      }
      walk(row,len+2,k);
    }
  }
  walk(0,m,0);
  for(let j=1;j<h;j++) {
    if(totals[j]!==4**j)throw Error("inverse total");
    for(let b=1;b<=2*j;b++)
      if(rightEdge[j][b][0]!==4**j/2**b)throw Error("conditional suffix total");
  }
  return {h,totals,whites,rightEdge};
}
function capVariance(N,windows) {
  let cov=0;
  if(N>windows.length)throw Error("missing horizontal window");
  for(let h=1;h<=N;h++){
    const a=windows[h-1];
    for(let j=1;j<h;j++) {
      const fixed=Math.max(0,h+2*j-N);
      const [tot,white]=fixed?a.rightEdge[j][fixed]:[a.totals[j],a.whites[j]];
      cov+=2*4**(-h)*(white/tot-.5);
    }
  }
  const v=4**(-N);
  return (N-1)/4+2/3-(12*N+2)*v/9-4*v*v/9+2*cov;
}

const H=Number(process.argv[2]||12);
const windows=Array.from({length:H},(_,i)=>windowCounts(i+1));
const variances=windows.map((_,i)=>capVariance(i+1,windows));
const covariance=windows.reduce((sum,row)=>sum+2*4**(-row.h)*row.whites.slice(1).reduce((s,w,j)=>s+w/row.totals[j+1]-.5,0),0);
console.log(JSON.stringify({H,windows,variances,varianceCorrectionCenter:2/3+2*covariance,absoluteCorrectionTail:2*(H/3+1/9)*4**(-H)},null,2));
