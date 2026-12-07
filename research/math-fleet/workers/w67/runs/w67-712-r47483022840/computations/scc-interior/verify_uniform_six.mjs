import { readFileSync } from "node:fs";

function verifyPureSix(packet){
 const D=BigInt(packet.denominator),m=BigInt(packet.m),M=Number(m); if(D!==1000000n||M<2||M>6)throw Error("parameter");
 const gcd=(a,b)=>b?gcd(b,a%b):a,rat=(n,d)=>{if(d===0n)throw Error("denominator");if(d<0n){n=-n;d=-d;}let g=gcd(n<0n?-n:n,d);return[n/g,d/g];};
 const cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,min=(a,b)=>cmp(a,b)<=0?a:b,max=(a,b)=>cmp(a,b)>=0?a:b;
 const at=(a,b,c,x)=>rat(a*x[0]**2n+b*x[0]*x[1]+c*x[1]**2n,x[1]**2n);
 function poly(a,b,c,l,h){let z=min(at(a,b,c,l),at(a,b,c,h));if(a>0n){const v=rat(-b,2n*a);if(cmp(l,v)<0&&cmp(v,h)<0)z=min(z,at(a,b,c,v));}return z;}
 const breaks=Array.from({length:M},(_,i)=>[1n,BigInt(i+1)]),zero=[0n,1n],half=[1n,2n],left=[9n,50n],right=[23n,100n];let last=zero,charts=0,patterns=0,budgets=0,cap4=0,minGap=null;
 for(const[lo,hi,prices,lower]of packet.charts){
  const l=lo.map(BigInt),h=hi.map(BigInt),q=prices.map(BigInt),y=lower.map(BigInt);
  if(cmp(last,l)!==0||cmp(l,h)>=0||l[1]<=0n||h[1]<=0n||q.length!==M||y.length!==M||[...q,...y].some(x=>x<0n))throw Error("malformed");
  if(breaks.some(v=>cmp(l,v)<0&&cmp(v,h)<0))throw Error("positive-part breakpoint");
  const sb=cmp(h,[1n,m])<=0?1n:0n;
  for(let mask=0;mask<2**M;mask++){let k=0n,J=0n,Q=0n;for(let i=0;i<M;i++)if(mask&(1<<i)){k++;Q+=q[i];for(let j=i+1;j<M;j++)if(!(mask&(1<<j)))J++;}
   const n=m-k,on=n===0n||cmp(h,[1n,n])<=0?1n:0n;
   const z=poly(D*(3n*on*n*n+2n*J-3n*m*m*sb),D*(-6n*on*n+6n*m*sb)-Q,3n*D*(on-sb),l,h);
   if(z[0]<0n)throw Error("row "+charts+" "+mask);patterns++;}
  if(l[0]===0n){if(y.some(v=>v!==0n))throw Error("zero endpoint");}
  else {
   const limit=Number((l[1]+l[0]-1n)/l[0]);
   for(let i=0;i<M;i++){if(y[i]>3n*D)throw Error("degree zero");
    for(let rr=1;rr<=limit;rr++){const r=BigInt(rr),cut=[1n,r];
     if(cmp(l,cut)<=0&&poly(3n*D*r*r,r*(q[i]-6n*D),3n*D-y[i],l,min(h,cut))[0]<0n)throw Error("active degree");
     if(cmp(h,cut)>=0&&poly(0n,r*q[i],-y[i],max(l,cut),h)[0]<0n)throw Error("inactive degree");budgets++;}
   }
  }
  const z=poly(3n*m*m*D*sb,y.reduce((a,x)=>a+x,0n)-6n*m*D*sb,(3n*sb-1n)*D,l,h);
  if(z[0]<0n)throw Error("objective");const gap=rat(z[0],z[1]*D);minGap=minGap===null?gap:min(gap,minGap);last=h;charts++;
 }
 if(cmp(last,[1n,1n])!==0)throw Error("incomplete");
 return {status:"EXACT_PURE_K2_LATTICE",B_vertices:M,charts,row_patterns:patterns,positive_integer_degree_budgets:budgets,minimum_exact_objective_margin:minGap.map(String)};
}

const packets = JSON.parse(readFileSync(new URL("./uniform-six-charts.json", import.meta.url), "utf8"));
if (packets.length !== 5 || packets.some((p, i) => p.m !== i + 2)) throw Error("missing cardinality");
console.log(JSON.stringify(packets.map(verifyPureSix), null, 2));
