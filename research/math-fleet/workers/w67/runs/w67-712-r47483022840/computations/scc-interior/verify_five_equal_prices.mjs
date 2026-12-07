import { readFileSync } from "node:fs";

function verifyFiveEqual(packet){
 const d=BigInt(packet.denominator);if(d!==100000n)throw Error("Wrong rational price scale");
 const gcd=(a,b)=>b?gcd(b,a%b):a,rat=(n,k)=>{if(k<0n){n=-n;k=-k;}const g=gcd(n<0n?-n:n,k);return [n/g,k/g];};
 const cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,min=(a,b)=>cmp(a,b)<=0?a:b;
 const at=(a,b,c,x)=>rat(a*x[0]**2n+b*x[0]*x[1]+c*x[1]**2n,x[1]**2n);
 let leaves=0,budgets=0,nonnegativeBudgets=0,minObjective=null,prior=[0n,1n];
 const kink=[2n,3n,4n,5n].map(v=>[1n,v]);
 function minPoly(a,b,c,l,h){let v=min(at(a,b,c,l),at(a,b,c,h));if(a>0n){const t=rat(-b,2n*a);if(cmp(l,t)<0&&cmp(t,h)<0)v=min(v,at(a,b,c,t));}return v;}
 for(const [left,right,price]of packet.charts){
  const l=left.map(BigInt),h=right.map(BigInt),q=price.map(BigInt);
  if(l[1]<=0n||h[1]<=0n||cmp(l,h)>=0||cmp(prior,l)!==0||q.length!==5||q.some(x=>x<0n||x>6n*d))throw Error("Partition or prices invalid");
  if(kink.some(v=>cmp(l,v)<0&&cmp(v,h)<0))throw Error("Unresolved endpoint of positive part");
  const side=cmp(h,[1n,5n])<=0?1n:0n;
  for(let mask=0;mask<32;mask++){
   let k=0n,inv=0n,qs=0n;for(let i=0;i<5;i++)if(mask&(1<<i)){k++;qs+=q[i];for(let j=i+1;j<5;j++)if(!(mask&(1<<j)))inv++;}
   const n=5n-k,on=n===0n||cmp(h,[1n,n])<=0?1n:0n;
   const a=d*(3n*on*n*n+2n*inv-75n*side),b=d*(-6n*on*n+30n*side)-qs,c=3n*d*(on-side);
   const z=minPoly(a,b,c,l,h);if(z[0]<0n)throw Error("Failed feasibility at chart "+leaves+" mask "+mask);if(z[0]>0n)nonnegativeBudgets++;budgets++;
  }
  const denom=12n*d*d,S=q.reduce((s,v)=>s+12n*d*v-v*v,0n),z=minPoly(75n*denom*side,S-30n*denom*side,(3n*side-1n)*denom,l,h);
  if(z[0]<0n)throw Error("Dual objective below one");
  const normalized=rat(z[0],z[1]*denom);minObjective=minObjective===null?normalized:min(minObjective,normalized);
  prior=h;leaves++;
 }
 if(cmp(prior,[1n,1n])!==0)throw Error("Missing terminal parameter");
 return {status:"EXACT_FIVE_EQUAL_CONTAINING_VERTICES_K2_DUAL",charts:leaves,row_pattern_inequalities:budgets,
  strictly_slack_pattern_inequalities:nonnegativeBudgets,coefficient:2,minimum_dual_objective_margin:minObjective.map(String),
  exact_method:"integer quadratic endpoints plus clipped vertex; rational interval coverage [0,1]"};
}

const charts=JSON.parse(readFileSync(new URL("./five-equal-price-charts.json",import.meta.url),"utf8"));
console.log(JSON.stringify(verifyFiveEqual(charts),null,2));
