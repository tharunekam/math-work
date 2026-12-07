// Exact necessary two-axis stripe charges for an unbroken domino rectangle.
// On a full row, the signs of its odd-width intervals sum to W mod 2. This
// determines their sign count and constrains the signed protruding heights.
export function dominoStripeGate(width,height,labels) {
 if(labels.length>30||width%2&&height%2)throw Error("requires at most 30 domino labels and an even-area rectangle");
 const byLabel=new Map(labels.map((k,i)=>[k,1<<i]));
 const amount=labels.map(k=>BigInt(k%2?k:0)),offset=amount.reduce((a,b)=>a+b,0n),cache=new Map([[0,1n<<offset]]);
 const X=BigInt(height*(width%2)/2),Y=width*(height%2)/2;
 function signs(mask){const last=cache.get(mask);if(last!==undefined)return last;
  const bit=mask&-mask,k=amount[31-Math.clz32(bit)],v=signs(mask^bit),ans=(v<<k)|(v>>k);cache.set(mask,ans);return ans;}
 return (remaining,line,trace)=>{
  let fx=0,fy=0,total=0;const heights=[];
  for(const [k,start,w,h] of trace){if(!(k%2))continue;
   if(w%2){fx|=byLabel.get(k);const protrudes=start+h-line;if(protrudes>0){total+=protrudes;heights.push(protrudes);}}
   else fy+=(start%2?-1:1)*k;
  }
  const pool=signs(remaining),diff=BigInt(Y-fy),possible=signs(fx)&(pool<<(X+diff))&(pool<<(X-diff));
  if(!possible)return false;
  const imbalance=width%2,p=(heights.length+imbalance)/2,half=(line*imbalance-total)/2;
  if(!Number.isInteger(p)||p>heights.length||!Number.isInteger(half))return false;
  const byCount=Array(p+1).fill(0n);byCount[0]=1n;let count=0;
  for(const z of heights){count++;for(let j=Math.min(p,count);j>0;j--)byCount[j]|=byCount[j-1]<<BigInt(z);}
  const shift=offset+BigInt(half);return !!(possible&(byCount[p]<<shift));
 };
}
