'use strict';
const {allFirstMinors}=require('./all-first-minors');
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


function verify(n,minorFunction=allFirstMinors) {
 const N=BigInt(n),unit=100000000000n,scale=1000000000n,up=1000001n,down=1000000n;
 const {C,P}=minorFunction(n),A=approximate(n);
 const floor=(p,q)=>p>=0n?p/q:-((-p+q-1n)/q),ceil=(p,q)=>-floor(-p,q);
 const abs=x=>x<0n?-x:x,max=(a,b)=>a>b?a:b;
 function root(x){if(x<=0n)return 0n;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let b=(a+x/a)/2n;if(b>=a)break;a=b;}return a*a===x?a:a+1n;}
 const G=Array.from({length:n},()=>Array(n));let rNorm=0n;
 for(let i=0;i<n;i++){let row=0n;
   for(let j=0;j<n;j++){
     const aa=A[i]*A[j],nom=N*N*C[i][j]*scale**2n;
     const dl=P*scale**2n*down**2n,du=P*scale**2n*up**2n;
     const lo=floor(unit*(nom*down**2n-aa*P*up**2n),dl),
           hi=ceil(unit*(nom*up**2n-aa*P*down**2n),du);
     G[i][j]=[lo,hi];row+=BigInt(Math.abs(i-j))*max(abs(lo),abs(hi));
   }
   rNorm=max(rNorm,ceil(row,N*N));
 }
 // An additional certified spectral bound from the maximum absolute row sum
 // of the square, with midpoint/error interval multiplication at the same unit.
 let rSquare=0n;
 for(let i=0;i<n;i++){let row=0n;
   for(let j=0;j<n;j++){let low=0n,high=0n;
     for(let k=0;k<n;k++){
       const w=BigInt(Math.abs(i-k)*Math.abs(k-j));if(!w)continue;
       const a=G[i][k],b=G[k][j],l=a[0]*b[0],u=a[0]*b[1],p=a[1]*b[0],q=a[1]*b[1];
       low-=w*max(max(-l,-u),max(-p,-q));high+=w*max(max(l,u),max(p,q));
     }row+=max(abs(low),abs(high));
   }rSquare=max(rSquare,row);
 }
 const alt=ceil(root(rSquare),N*N);if(alt<rNorm)rNorm=alt;
 const gaps=[];let min=null,maxLinear=0n,maxQuadratic=0n;
 for(let d=1;d<n-1;d++){let sum=0n,linear=0n,quadratic=0n;
   for(let i=0;i<n;i++){let lo=0n,hi=0n,row=0n;
     for(const [e,s] of [[d,1],[d+1,-1]])for(const j of [i-e,i+e])if(j>=0&&j<n){
       const [a,b]=G[i][j];if(s===1){lo+=a;hi+=b;}else{lo-=b;hi-=a;}
       row+=max(abs(a),abs(b));}
     sum+=lo;const u=max(abs(lo),abs(hi));linear+=u*u;quadratic=max(quadratic,row);
   }
   const l=root(linear);gaps.push([String(sum),String(l),String(quadratic)]);
   if(min===null||sum<min)min=sum;maxLinear=max(maxLinear,l);maxQuadratic=max(maxQuadratic,quadratic);
 }
 return {order:n,units:String(unit),naturalPermanent:String(P),scaleError:'1.000001 multiplicative',
   RoperatorUpper:String(rNorm),minimumLagSum:String(min),maximumGradientLength:String(maxLinear),
   maximumLagOperator:String(maxQuadratic),lagRows:gaps};
}
module.exports={verify};
if(require.main===module){const rows=[];for(let n=+process.argv[2];n<=+(process.argv[3]||process.argv[2]);n++)rows.push(verify(n));console.log(JSON.stringify(rows,null,2));}
