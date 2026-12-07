import { readFileSync } from "node:fs";

function verifyMixedPrices(packet){
 const m=BigInt(packet.m),M=Number(m),d=BigInt(packet.price_denominator);if(![6,7,8].includes(M)||d!==1000000n)throw Error("Unexpected parameters");
 const gcd=(a,b)=>b?gcd(b,a%b):a,rat=(n,k)=>{if(k<0n){n=-n;k=-k;}const g=gcd(n<0n?-n:n,k);return[n/g,k/g];};
 const cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,min=(a,b)=>cmp(a,b)<=0?a:b;
 const at=(a,b,c,x)=>rat(a*x[0]**2n+b*x[0]*x[1]+c*x[1]**2n,x[1]**2n);
 function minPoly(a,b,c,l,h){let z=min(at(a,b,c,l),at(a,b,c,h));if(a>0n){const v=rat(-b,2n*a);if(cmp(l,v)<0&&cmp(v,h)<0)z=min(z,at(a,b,c,v));}return z;}
 const breaks=Array.from({length:M-1},(_,i)=>[1n,BigInt(i+2)]),zero=[0n,1n],half=[1n,2n];
 let past=zero,charts=0,patterns=0,strictBudgets=0,minGap=null,modes=[0,0];
 for(const[L,H,mode,prices]of packet.charts){
  const l=L.map(BigInt),h=H.map(BigInt),q=prices.map(BigInt);
  if(cmp(past,l)!==0||cmp(l,h)>=0||l[1]<=0n||h[1]<=0n||q.length!==M||q.some(v=>v<0n||v>6n*d)||![0,1].includes(mode))throw Error("Malformed chart");
  if(breaks.some(v=>cmp(l,v)<0&&cmp(v,h)<0))throw Error("Positive part breakpoint inside chart");
  const sb=cmp(h,[1n,m])<=0?1n:0n;
  for(let mask=0;mask<2**M;mask++){let k=0n,J=0n,Q=0n;for(let i=0;i<M;i++)if(mask&(1<<i)){k++;Q+=q[i];for(let j=i+1;j<M;j++)if(!(mask&(1<<j)))J++;}
   const n=m-k,on=n===0n||cmp(h,[1n,n])<=0?1n:0n,raw=mode===0?k:n,R=raw>0n?raw:1n;
   const a=d*(3n*on*n*n*R+8n*J-3n*m*m*sb*R),b=d*R*(-6n*on*n+6n*m*sb)-R*Q,c=3n*d*R*(on-sb),z=minPoly(a,b,c,l,h);
   if(z[0]<0n)throw Error("Row dual failed in m="+M+", chart "+charts+", mask "+mask);
   patterns++;if(z[0]>0n)strictBudgets++;
  }
  const D=12n*d*d,S=q.reduce((s,x)=>s+12n*d*x-x*x,0n),z=minPoly(3n*m*m*D*sb,S-6n*m*D*sb,(3n*sb-1n)*D,l,h);
  if(z[0]<0n)throw Error("Nonpositive lower objective");
  const g=rat(z[0],z[1]*D);minGap=minGap===null?g:min(minGap,g);modes[mode]++;past=h;charts++;
 }
 if(cmp(past,half)!==0)throw Error("Incomplete parameter domain");
 return {status:"EXACT_MIXED_CARDINALITY_PRICE_K8",B_vertices:M,charts,price_mode_counts:modes,all_row_pattern_budgets:patterns,strict_pattern_budgets:strictBudgets,minimum_exact_dual_margin:minGap.map(String)};
}

const packets = JSON.parse(readFileSync(new URL("./mixed-cardinality-price-charts.json", import.meta.url), "utf8"));
console.log(JSON.stringify(packets.map(verifyMixedPrices), null, 2));
