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
function verify(n,lim=n){
const a=approximate(n),sf=1000000000n,up=1000001n,dn=1000000n,U=1000000000n,B=[],D=[];
for(let d=1;d<n;d++){let s=0n,r=0n;for(let i=0;i+d<n;i++){const v=a[i]*a[i+d];s+=v;r+=v*v;}B[d]=s;D[d]=r;}
let change=0n,minD=null,worst=null,worstAt=0;for(let d=1;d<n-1;d++){const den=sf*sf*up*up*dn*dn,w=B[d]*up**4n-B[d+1]*dn**4n,hi=(U*w+den-1n)/den;if(hi>change)change=hi;
const diff=(D[d]*dn**8n-D[d+1]*up**8n)*U/(sf**4n*up**4n*dn**4n);if(minD===null||minD>diff)minD=diff;const aa=BigInt(Math.max(d+2,2*d-lim+2)),cc=aa*diff/BigInt(n)-2n*hi;if(worst===null||cc<worst){worst=cc;worstAt=d;}}
const m=A=>A.map(v=>Array(n).fill(0));const gl=m(a),gh=m(a),res=1000000n;
for(let i=0;i<n;i++)for(let k=0;k<n;k++){let v=a[i]*a[k],d=BigInt(Math.abs(i-k)),N=BigInt(n);const l=v*dn*dn,h=v*up*up,den=sf*sf*dn*dn*up*up;
 const lower=l*dn*dn,upper=h*up*up,dd=den*den*N;
 gl[i][k]=Number((2n*d*lower**2n-upper*den*N)*res/dd)-1;
 gh[i][k]=Number((2n*d*upper**2n-lower*den*N)*res/dd)+1;
}
const gap=[];for(let d=1;d<n-1;d++){gap[d]=[[],[]];for(let i=0;i<n;i++){let l=0,h=0;for(const [k,t]of [[i-d,1],[i+d,1],[i-d-1,-1],[i+d+1,-1]])if(k>=0&&k<n){l+=t>0?gl[i][k]:-gh[i][k];h+=t>0?gh[i][k]:-gl[i][k];}gap[d][0][i]=l;gap[d][1][i]=h;}}
let GD=0n,GO=0n;for(let d=1;d<n-1;d++)for(let e=d;e<n-1;e++){let sum=0n;for(let i=0;i<n;i++){
 const A=BigInt(gap[d][0][i]),B=BigInt(gap[d][1][i]),C=BigInt(gap[e][0][i]),D=BigInt(gap[e][1][i]),p=[A*C,A*D,B*C,B*D].reduce((p,q)=>p>q?p:q);sum+=p;}
 if(d===e){if(sum>GD)GD=sum;}else if(sum>GO)GO=sum;}
return {n,diagonalGram:Number((U*GD+res*res-1n)/(res*res)),offGram:Number((U*GO+res*res-1n)/(res*res)),rawLowerUnits:Number(worst),worstAt,upperAdjacentScaleProduct:Number(change),lowerAdjacentSquaredProduct:Number(minD),unit:Number(U)};
}
module.exports={verify};