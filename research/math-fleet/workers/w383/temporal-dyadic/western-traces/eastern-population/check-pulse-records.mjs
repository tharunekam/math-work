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
 return {summary,common}
}
const out=diagonalPulse(37,2**18),m=out.common/2,n=out.summary.reduce((sum,d)=>sum+m*d.evenNumerator/d.evenDenominator,0);
if(out.summary.length!==38||out.common!==524288||n!==4871044)throw Error("unexpected front count");
console.log(JSON.stringify({maximum_lag:37,even_block:m,front_black:n,diagonals:out.summary},null,2));
