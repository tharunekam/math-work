function diagonalPulse(maxDelay,maxPeriod){
 const words=[new Uint8Array([1])],summary=[{delay:0,period:1,evenNumerator:1,evenDenominator:1}],zero=new Uint8Array([0]);let common=2;
 for(let r=1;r<=maxDelay;r++){
  let a=words[r-1],b=r>=2?words[r-2]:zero;
  const P=Math.max(2,a.length,b.length);if(P>maxPeriod)break;
  let d=new Uint8Array(2*P);
  for(let j=1;j<2*P;j++){let h=a[j%a.length],k=b[(j+1)%b.length];d[j]=d[j-1]^(j%2?h&(1^k):(1^h)&k)}
  let m=d.length;while(m>1){let ok=true;for(let i=0;i<m/2;i++)if(d[i]!==d[m/2+i]){ok=false;break}if(!ok)break;m/=2}
  d=d.slice(0,m);words.push(d);let n=0;for(let i=0;i<Math.max(2,m);i+=2)n+=d[i%m];
  summary.push({delay:r,period:m,evenNumerator:n,evenDenominator:Math.max(1,m/2)});common=Math.max(common,m)
 }
 return {summary,common,words}
}

const out=diagonalPulse(40,2**20),rows=out.words;
const d=row=>row.reduce((a,b)=>a+b,0)/row.length;
const val=(r,j)=>{const a=rows[r],p=a.length;return a[((j%p)+p)%p]};
let P=2, previous=false,checked=[];
for(let r=1;r+1<rows.length;r++){
  const newPeriod=rows[r].length;
  if(newPeriod<=P){previous=false;continue}
  if(newPeriod!==2*P)throw Error('bad double');
  const q=j=>val(r+1,j)^val(r+1,j-1);
  for(let j=0;j<P;j++)if(q(j)+q(j+P)!==((j%2)^val(r-1,j+1)))throw Error('wrong paired increment');
  const mismatch=Array.from({length:rows[r-1].length},(_,j)=>val(r-1,j)^val(r-1,j-1)).reduce((a,b)=>a+b,0)/rows[r-1].length;
  if(d(rows[r+1])+mismatch/4<1/4)throw Error("two-step inequality");
  if(previous && P>=8){
    const olderRecord=r>=4 && out.summary[r-3].period>Math.max(2,...out.summary.slice(0,r-3).map(z=>z.period));
    const olderHole=olderRecord?0:d(rows[r-3]);
    if(d(rows[r+1])+(d(rows[r-2])+olderHole)/4<3/16)throw Error("pair two-step");
  }
  if(d(rows[r+1])+d(rows[r-1])/4<1/8)throw Error('density inequality');
  if(previous && P>=4 && (rows[r+1].length>2*P||d(rows[r+1])<1/8))throw Error('pair end');
  checked.push({r,P,previous,dleft:d(rows[r-1]),dright:d(rows[r+1])});
  previous=true;P=newPeriod;
}
console.log(JSON.stringify({max_lag:rows.length-1,records_tested:checked.length,records:checked},null,2));
