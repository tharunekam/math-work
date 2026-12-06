"use strict";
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




const unit=1000n,U=1000000000n,c=1000001n,g=1000000n,A=1024n;
function ceil(x,y){return (x+y-1n)/y;}
function safe(x){const y=Number(x);if(!Number.isSafeInteger(y))throw Error("integer magnitude");return y;}
function quadBudget(n,z){return Math.floor(Math.sqrt(z/1000)*n)+2;}
// Find exact assignment prices. The final upper bound is subsequently obtained directly
// from those prices, so the proof does not require the optimization routine.
function prices(cost){
 const N=cost.length-1,uc=new Float64Array(N+1),vc=new Float64Array(N+1),p=new Int32Array(N+1),way=new Int32Array(N+1);
 for(let i=1;i<=N;i++){
  p[0]=i;let col=0;const mv=new Float64Array(N+1).fill(Infinity),used=new Uint8Array(N+1);
  do{used[col]=1;const h=p[col],row=cost[h];let d=Infinity,b=0;
   for(let j=1;j<=N;j++)if(!used[j]){const t=-row[j]-uc[h]-vc[j];if(t<mv[j]){mv[j]=t;way[j]=col;}if(mv[j]<d){d=mv[j];b=j;}}
   for(let j=0;j<=N;j++)if(used[j]){uc[p[j]]+=d;vc[j]-=d;}else mv[j]-=d;col=b;
  }while(p[col]);
  do{const h=way[col];p[col]=p[h];col=h;}while(col);
 }
 return {psi:Array.from(vc,k=>-k),p};
}
function lowerPanel(n,qlo,qhi,vl,vh,sigma,record){
 if(!Number.isInteger(n)||n<21||n>169||record.order!==n||record.units!=="100000000000")throw Error("lag domain");
 const N=BigInt(n),Z=1000000n,eu=100000000000n,ares=1000000000n;
 function ceildiv(a,b){return a>=0n?(a+b-1n)/b:a/b;}
 function floor(a,b){return -ceildiv(-a,b);}
 function root(a,b){let l=0n,h=Z;while(h*h*b<a*Z*Z)h*=2n;while(h-l>1n){const m=(l+h)/2n;if(m*m*b<a*Z*Z)l=m;else h=m;}return h;}
 const w=approximate(n).map(a=>a*1000000n/1000001n),a=w.map(v=>v*BigInt(vl)/(ares)),b0=a.reduce((x,y)=>x<y?x:y),ss=BigInt(sigma),sr=root(ss,Z);
 const f=Array(n).fill(0n),w2=Array(n).fill(0n);
 for(let d=n-2;d>=1;d--){const [m,g,o]=record.lagRows[d-1].map(BigInt);
  const M=floor((2n*b0*a[d]-b0*b0)*2n*eu+(m*Z-2n*sr*g-ss*o)*Z,2n*eu*Z);
  f[d]=f[d+1]+M;}
 for(let d=1;d<n;d++){let y=0n;for(let i=0;i+d<n;i++)y+=(w[i]*w[i+d])**2n;
  w2[d]=2n*Z*y/(ares**4n*N*N);}
 const dist=Math.floor(n*Math.sqrt(qhi/100000))+2;
 if(100000n*BigInt(dist)**2n<N*N*BigInt(qhi))throw Error("movement radius");
 const base=Array.from({length:n},()=>Array(n).fill(0n)),bend=base.map(r=>r.slice());
 for(let d=1;d<n;d++)for(let k=Math.max(1,d-dist);k<=Math.min(n-1,d+dist);k++){
  const y=BigInt(k),v=BigInt(d),lo=BigInt(vl)**2n*y-Z**2n*v,hi=Z**2n*v-BigInt(vh)**2n*y,delta=lo>hi?(lo>0n?lo:0n):(hi>0n?hi:0n);
  base[d][k]=2n*f[d]*(y-v);bend[d][k]=w2[d]*delta*delta/(Z**4n);}
 const en=N*N*BigInt(qlo),targets=[0,10,20,30,40,50,60,70,80,100,120,150,180,210,240,270,300,330,360,390,420,440,450,460,470,480,490,500,510,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,630,640,650,660,670,680,690,700,710,720,730,740,750,760,770,780,790,800,810,820,830,840,850,860,900,950,1000,1200,1500,2000],best=targets.map(()=>-10000000000n),bestAt=targets.map(()=>null);
 for(const t of [0,250,500,750,1000,1500,2000]){
  for(const l of [1100,1140,1170,1190,1210,1230,1250,1280,1310,1340,1370,1400,1430,1460,1500,1550,1600,1650,1700]){
   const cost=Array.from({length:n},(_,d)=>Float64Array.from({length:n},(_,k)=>!d||!k||Math.abs(k-d)>dist?-1e13:safe(-base[d][k]-BigInt(t)*bend[d][k]/1000n+BigInt(l*(k-d)**2)*1000n)));
   const {psi}=prices(cost);if(psi.some(v=>!Number.isSafeInteger(v)))throw Error("proposed price");
   let sup=0n;for(let d=1;d<n;d++){let h=null;for(let k=Math.max(1,d-dist);k<=Math.min(n-1,d+dist);k++){
    const v=BigInt(cost[d][k])-BigInt(psi[k]);if(h===null||v>h)h=v;}
    sup+=h+BigInt(psi[d]);}
   if(sup<0n)throw Error("identity is feasible");
   for(let b=0;b<targets.length;b++){const lv=BigInt(l)*1000n-BigInt(t*targets[b])-ceildiv(100000n*sup,en);
    if(lv>best[b]){best[b]=lv;bestAt[b]=[t,l];}}
  }}
 const emin=Math.ceil(n*n*qlo/100000),emax=Math.floor(n*n*qhi/100000);
 if(emin===emax&&emin>=2&&emin%2===0){
  const ts=[0,250,500,750,1000,1500,2000,3000,4000,6000,8000,12000],L=BigInt(emin);
  const table=require("./exact-energy-path").maximize(n,emin,ts.map(t=>(d,k)=>-base[d][k]-BigInt(t)*bend[d][k]/1000n)).best;
  for(let z=0;z<ts.length;z++)for(let j=0;j<best.length;j++){const v=-ceildiv(table[z],L)-BigInt(ts[z]*targets[j]);if(v>best[j])best[j]=v;}
 }
 return {order:n,low:qlo,high:qhi,vmin:vl,vmax:vh,square:sigma,unit:1000000,caps:targets,net:best.map(Number),prices:bestAt};
}
module.exports={lowerPanel};
