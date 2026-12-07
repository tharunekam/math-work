function gcd(a,b){while(b!==0){const t=a%b;a=b;b=t;}return a;}
function uniqueTriples(A){
  const seen=new Set();
  for(let k=0;k<A.length;k++)for(let j=0;j<=k;j++)for(let i=0;i<=j;i++)
    if(seen.has(A[i]+A[j]+A[k]))throw Error('false B3 input');else seen.add(A[i]+A[j]+A[k]);
}
function audit(T,w,spacing) {
  uniqueTriples(T);
  const n=T.length,L=w.reduce((a,b)=>a*b/gcd(a,b),1),c=w.map(v=>L/v);
  const H=c.reduce((a,b)=>a+b,0),mw=Math.min(...w);
  const harmonic=2*L<=mw*H, denominator=harmonic?H:L;
  const yieldNum=harmonic?2*L:mw*L,counts=(harmonic?c.map(x=>2*x):c.map(x=>mw*x));
  let missing=2*denominator-counts.reduce((a,b)=>a+b,0);
  for(let i=0;i<n;i++){const add=Math.min(missing,denominator-counts[i]);counts[i]+=add;missing-=add;}
  if(missing||counts.some(x=>x>denominator))throw Error('credit completion');
  const halves=[];
  counts.forEach((v,i)=>{for(let k=0;k<v;k++)halves.push(i);});
  const m=T[halves[denominator-1]];
  const high=4*(T[n-1]+spacing)+1, A=[...T,high];uniqueTriples(A);
  const D=new Set();for(let j=0;j<A.length;j++)for(let i=0;i<j;i++)D.add(A[j]-A[i]);
  const graph=new Map(), degree=Array(n).fill(0);
  for(let j=0;j<denominator;j++){
    const i=halves[j],k=halves[denominator+j], t=high-T[i]-T[k];
    if(i===k||T[i]>m||T[k]<m||t<=spacing)throw Error('median pairing');
    if(t<high-m-T[n-1]||t>high-m-T[0])throw Error('support-width');
    if(T.some((a,c)=>D.has(a+t)!==(c===i||c===k)))throw Error('native binary column');
    graph.set(t,1+(graph.get(t)||0));degree[i]++;degree[k]++;
  }
  if(graph.size>n||Math.min(...degree.map((v,i)=>v*w[i]))!==yieldNum)throw Error('optimum');
  if(degree.some((v,i)=>v!==counts[i]))throw Error('marginal');
  const sorted=Array.from(graph.entries()).sort((a,b)=>a[0]-b[0]);
  return {anchors:T,weights:w,weightedMedian:m,nativeHigh:high,denominator,
    optimumNumerator:yieldNum,actualDegrees:degree,support:sorted,
    actualWidth:sorted.at(-1)[0]-sorted[0][0],allowedWidth:T[n-1]-T[0]};
}
function main() {
  const seed=[0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566];
  const out=[];
  for(let n=2;n<=9;n++)for(let cut=0;cut<=2;cut++)for(const w of [
      Array(n).fill(1),Array.from({length:n},(_,i)=>1+i),Array.from({length:n},(_,i)=>i%3===0?1:8),
      Array.from({length:n},(_,i)=>i===n-1?1:6)]) {
    out.push(audit(seed.slice(cut,cut+n),w,100000));
  }
  const sharp=out.find(r=>r.anchors.join(',')==='0,1,4'&&r.weights.join(',')==='1,1,1');
  if(!sharp||sharp.actualWidth!==4||sharp.support.length!==3||sharp.optimumNumerator*3!==2*sharp.denominator)
    throw Error('sharp three-site example');
  return out;
}
if(typeof process!=='undefined'&&process.argv)console.log(JSON.stringify(main(),null,2));