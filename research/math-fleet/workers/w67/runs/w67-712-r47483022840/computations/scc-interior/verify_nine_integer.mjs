import { readFileSync } from "node:fs";

function verifyNine(packet){
 const D=BigInt(packet.price_denominator),m=9n; if(D!==1000000n||packet.m!==9)throw Error("parameter");
 const gcd=(a,b)=>b?gcd(b,a%b):a,rat=(n,d)=>{if(d===0n)throw Error("denominator");if(d<0n){n=-n;d=-d;}let g=gcd(n<0n?-n:n,d);return[n/g,d/g];};
 const cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,min=(a,b)=>cmp(a,b)<=0?a:b,max=(a,b)=>cmp(a,b)>=0?a:b;
 const at=(a,b,c,x)=>rat(a*x[0]**2n+b*x[0]*x[1]+c*x[1]**2n,x[1]**2n);
 function poly(a,b,c,l,h){let z=min(at(a,b,c,l),at(a,b,c,h));if(a>0n){const v=rat(-b,2n*a);if(cmp(l,v)<0&&cmp(v,h)<0)z=min(z,at(a,b,c,v));}return z;}
 const breaks=Array.from({length:8},(_,i)=>[1n,BigInt(i+2)]),zero=[0n,1n],half=[1n,2n],left=[9n,50n],right=[23n,100n];let last=zero,charts=0,patterns=0,budgets=0,cap4=0,minGap=null;
 for(const[lo,hi,mode,cap,prices,lower]of packet.charts){
  const l=lo.map(BigInt),h=hi.map(BigInt),q=prices.map(BigInt),y=lower.map(BigInt),C=BigInt(cap);
  if(cmp(last,l)!==0||cmp(l,h)>=0||l[1]<=0n||h[1]<=0n||q.length!==9||y.length!==9||[...q,...y].some(x=>x<0n)||![0,1].includes(mode)||![4,8].includes(cap))throw Error("malformed");
  if(cap===4){if(cmp(l,left)<0||cmp(h,right)>0)throw Error("unrestricted phase");cap4++;}
  if(breaks.some(v=>cmp(l,v)<0&&cmp(v,h)<0))throw Error("positive-part breakpoint");
  const sb=cmp(h,[1n,m])<=0?1n:0n;
  for(let mask=0;mask<512;mask++){let k=0n,J=0n,Q=0n;for(let i=0;i<9;i++)if(mask&(1<<i)){k++;Q+=q[i];for(let j=i+1;j<9;j++)if(!(mask&(1<<j)))J++;}
   const n=m-k,on=n===0n||cmp(h,[1n,n])<=0?1n:0n,raw=mode===0?k:n,R=raw<1n?1n:raw>C?C:raw;
   const z=poly(D*(3n*on*n*n*R+8n*J-3n*m*m*sb*R),D*R*(-6n*on*n+6n*m*sb)-R*Q,3n*D*R*(on-sb),l,h);
   if(z[0]<0n)throw Error("row "+charts+" "+mask);patterns++;}
  if(l[0]===0n){if(y.some(v=>v!==0n))throw Error("zero endpoint");}
  else {
   const limit=Number((l[1]+l[0]-1n)/l[0]);
   for(let i=0;i<9;i++){if(y[i]>3n*D)throw Error("degree zero");
    for(let rr=1;rr<=limit;rr++){const r=BigInt(rr),cut=[1n,r];
     if(cmp(l,cut)<=0&&poly(3n*D*r*r,r*(q[i]-6n*D),3n*D-y[i],l,min(h,cut))[0]<0n)throw Error("active degree");
     if(cmp(h,cut)>=0&&poly(0n,r*q[i],-y[i],max(l,cut),h)[0]<0n)throw Error("inactive degree");budgets++;}
   }
  }
  const z=poly(3n*m*m*D*sb,y.reduce((a,x)=>a+x,0n)-6n*m*D*sb,(3n*sb-1n)*D,l,h);
  if(z[0]<0n)throw Error("objective");const gap=rat(z[0],z[1]*D);minGap=minGap===null?gap:min(gap,minGap);last=h;charts++;
 }
 if(cmp(last,half)!==0)throw Error("incomplete");
 return {status:"EXACT_NINE_INTEGER_MULTIPLE_SIDE",charts,unrestricted_charts:charts-cap4,four_completion_charts:cap4,row_patterns:patterns,positive_integer_degree_budgets:budgets,minimum_exact_objective_margin:minGap.map(String)};
}

function verifyNinePairs(packet){
 const D=BigInt(packet.price_denominator),m=9n; if(D!==1000000n||packet.m!==9)throw Error("parameter");
 const gcd=(a,b)=>b?gcd(b,a%b):a,rat=(n,d)=>{if(d===0n)throw Error("denominator");if(d<0n){n=-n;d=-d;}let g=gcd(n<0n?-n:n,d);return[n/g,d/g];};
 const cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,min=(a,b)=>cmp(a,b)<=0?a:b,max=(a,b)=>cmp(a,b)>=0?a:b;
 const at=(a,b,c,x)=>rat(a*x[0]**2n+b*x[0]*x[1]+c*x[1]**2n,x[1]**2n);
 function poly(a,b,c,l,h){let z=min(at(a,b,c,l),at(a,b,c,h));if(a>0n){const v=rat(-b,2n*a);if(cmp(l,v)<0&&cmp(v,h)<0)z=min(z,at(a,b,c,v));}return z;}
 const breaks=Array.from({length:8},(_,i)=>[1n,BigInt(i+2)]),zero=[0n,1n],half=[1n,2n],left=[9n,50n],right=[23n,100n];let last=left,charts=0,patterns=0,budgets=0,pairBudgets=0,minGap=null;
 const profils=packet.denominator_profiles.map(e=>e.map(BigInt));if(profils.some(v=>v.length!==10||v.some(z=>z<1n||z>9n)))throw Error("profile");const counts=Array.from({length:512},(_,n)=>n.toString(2).replaceAll("0","").length),pairs=[];for(let E=0;E<512;E++)for(let F=0;F<512;F++)if((E&~F)&&(F&~E)){let n=BigInt(counts[E&~F]);for(let P of profils){if(n>P[counts[E]]&&n>P[counts[F]])throw Error("invalid path price");}if(n>=5n)pairs.push([E,F]);}if(pairs.length!==9975)throw Error("pair roster");
 for(const[lo,hi,mode,prices,lower,credit]of packet.charts){
  const l=lo.map(BigInt),h=hi.map(BigInt),q=prices.map(BigInt),y=lower.map(BigInt),G=BigInt(credit);
  if(cmp(last,l)!==0||cmp(l,h)>=0||l[1]<=0n||h[1]<=0n||q.length!==9||y.length!==9||[...q,...y].some(x=>x<0n)||![0,1].includes(mode)||G<0n)throw Error("malformed");
  const slacks=[];
  if(breaks.some(v=>cmp(l,v)<0&&cmp(v,h)<0))throw Error("positive-part breakpoint");
  const sb=cmp(h,[1n,m])<=0?1n:0n;
  for(let mask=0;mask<512;mask++){let k=0n,J=0n,Q=0n;for(let i=0;i<9;i++)if(mask&(1<<i)){k++;Q+=q[i];for(let j=i+1;j<9;j++)if(!(mask&(1<<j)))J++;}
   const n=m-k,on=n===0n||cmp(h,[1n,n])<=0?1n:0n,R=profils[mode][Number(k)];
   const z=poly(D*(3n*on*n*n*R+8n*J-3n*m*m*sb*R),D*R*(-6n*on*n+6n*m*sb)-R*Q,3n*D*R*(on-sb),l,h);
   if(z[0]<0n)throw Error("row "+charts+" "+mask);slacks.push(rat(z[0],z[1]*R));patterns++;}
  for(let [E,F] of pairs){const a=slacks[E],b=slacks[F];if(a[0]*b[1]+b[0]*a[1]<G*a[1]*b[1])throw Error("pair credit "+charts+" "+E+" "+F);pairBudgets++;}
  if(l[0]===0n){if(y.some(v=>v!==0n))throw Error("zero endpoint");}
  else {
   const limit=Number((l[1]+l[0]-1n)/l[0]);
   for(let i=0;i<9;i++){if(y[i]>3n*D)throw Error("degree zero");
    for(let rr=1;rr<=limit;rr++){const r=BigInt(rr),cut=[1n,r];
     if(cmp(l,cut)<=0&&poly(3n*D*r*r,r*(q[i]-6n*D),3n*D-y[i],l,min(h,cut))[0]<0n)throw Error("active degree");
     if(cmp(h,cut)>=0&&poly(0n,r*q[i],-y[i],max(l,cut),h)[0]<0n)throw Error("inactive degree");budgets++;}
   }
  }
  const z=poly(3n*m*m*D*sb,G+y.reduce((a,x)=>a+x,0n)-6n*m*D*sb,(3n*sb-1n)*D,l,h);
  if(z[0]<0n)throw Error("objective");const gap=rat(z[0],z[1]*D);minGap=minGap===null?gap:min(gap,minGap);last=h;charts++;
 }
 if(cmp(last,right)!==0)throw Error("incomplete");
 return {status:"EXACT_NINE_EXPENSIVE_PATH_CASE",charts,path_pairs:pairs.length,pair_budgets:pairBudgets,row_patterns:patterns,positive_integer_degree_budgets:budgets,minimum_exact_objective_margin:minGap.map(String)};
}

const packets = JSON.parse(readFileSync(new URL("./nine-integer-charts.json", import.meta.url), "utf8"));
console.log(JSON.stringify([verifyNine(packets[0]), verifyNinePairs(packets[1])], null, 2));
