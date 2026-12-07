function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}
const Z=1000000000n,F=1000001n,G=1000000n;
function ceil(a,b){return a<0n?a/b:(a+b-1n)/b;}
function floor(a,b){return -ceil(-a,b);}
function abs(x){return x<0n?-x:x;}
function sqrtUp(x){if(x===0n)return 0n;let a=1n<<BigInt((x.toString(2).length+1)>>1);for(;;){const b=(a+x/a)/2n;if(b>=a)break;a=b;}return a*a===x?a:a+1n;}
function signed(lo,hi,c){return c<0n?[hi*c,lo*c]:[lo*c,hi*c];}
function verify(first,last){
 const rows=[];
 for(let n=first;n<=last;n++){const N=BigInt(n),A=approximate(n),chi=A.map((_,j)=>BigInt(Math.sign(n-1-2*j)));
 const lo=A.map(a=>A.map(b=>floor(a*b*G*G,Z*F*F))),hi=A.map(a=>A.map(b=>ceil(a*b*F*F,Z*G*G)));
 function action(v){
  return A.map((_,i)=>{let a=0n,b=0n;for(let j=0;j<n;j++){const [p,q]=signed(lo[i][j],hi[i][j],v[j]*BigInt(Math.abs(i-j)));a+=p;b+=q;}
   return [floor(a,Z*N*N),ceil(b,Z*N*N)];});
 }
 const ch=chi.map(v=>v*Z),nat=action(ch),w=nat.map(([l,h])=>(l+h)/2n);
 for(let i=0;i<n;i++)if(w[i]!==-w[n-1-i])throw Error("antisymmetry");
 for(let orphan=n%2?0:-1;orphan<(n%2?Math.floor(n/2):0);orphan++){
  const x=w.map((v,i)=>i===orphan||n-1-i===orphan?0n:v),xx=x.reduce((a,b)=>a+b*b,0n),pct=x.reduce((a,b)=>a>abs(b)?a:abs(b),0n);
  const sx=action(x),v0=450000000n;let base=0n,variance=0n,c0=0n,c1=0n;
  for(let i=0;i<n;i++){const a=signed(...nat[i],x[i]),b=signed(...sx[i],ch[i]);base+=a[0];const l=floor(a[0]+b[0],Z),h=ceil(a[1]+b[1],Z);c0+=l;c1+=h;const z=abs(l-v0)>abs(h-v0)?l-v0:h-v0;variance+=z*z;}
  let minGap=null,lastHi=0n;const lag=[];
  for(let d=1;d<n;d++){let a=0n,b=0n;for(let i=0;i+d<n;i++){const h=x[i]*chi[i+d]+x[i+d]*chi[i],v=signed(lo[i][i+d],hi[i][i+d],h);a+=v[0];b+=v[1];}lag[d]=[floor(a,Z),ceil(b,Z)];}
  for(let d=1;d<n-1;d++){const v=lag[d][0]-lag[d+1][1];if(minGap===null||v<minGap)minGap=v;}
  if(c0<0n)throw Error("mean gradient sign");
  rows.push({order:n,orphan,normSquaredUpper:Number(ceil(xx,N*Z)),maxEntry:Number(pct),baseLower:Number(floor(base,N*Z)),minimumLag:Number(minGap),gradientMeanUpper:Number(ceil(c1,N)),gradientDeviation:Number(sqrtUp(ceil(variance,N)))});
 }
 }return {first,last,unit:Number(Z),rows};
}
module.exports={verify};