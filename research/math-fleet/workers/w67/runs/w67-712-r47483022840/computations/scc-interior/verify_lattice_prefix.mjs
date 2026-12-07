import { readFileSync } from "node:fs";

function verifyLattice(p){
 const D=BigInt(p.denominator),dis=p.discrete;if(D!==1000000n||typeof dis!=="boolean")throw Error("parameters");
 const gcd=(a,b)=>b?gcd(b,a%b):a,rat=(n,d)=>{if(d<0n){n=-n;d=-d;}let g=gcd(n<0n?-n:n,d);return[n/g,d/g];},cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,min=(a,b)=>cmp(a,b)<=0?a:b,max=(a,b)=>cmp(a,b)>=0?a:b;
 const at=(a,b,c,x)=>rat(a*x[0]**2n+b*x[0]*x[1]+c*x[1]**2n,x[1]**2n);
 function poly(a,b,c,l,h){let v=min(at(a,b,c,l),at(a,b,c,h));if(a>0n){let j=rat(-b,2n*a);if(cmp(l,j)<0&&cmp(j,h)<0)v=min(v,at(a,b,c,j));}return v;}
 let last=dis?[5n,23n]:[20n,87n],charts=0,patterns=0,budgets=0,gap=null;
 for(const[L,H,rn,qq,yy]of p.charts){
  let l=L.map(BigInt),h=H.map(BigInt),r=BigInt(rn),q=qq.map(BigInt),ys=yy.map(BigInt);
  if(cmp(last,l)!==0||cmp(l,h)>=0||l[1]<=0n||h[1]<=0n||q.length!==rn||ys.length!==rn||q.some(z=>z<0n||z>6n*D)||ys.some(z=>z<0n)||rn<2||rn>5||cmp(l,[1n,r])<0||cmp(h,[1n,r-1n])>0)throw Error("chart");
  for(let E=0;E<1<<rn;E++){let k=0n,J=0n,Q=0n;for(let i=0;i<rn;i++)if(E&(1<<i)){k++;Q+=q[i];for(let j=i+1;j<rn;j++)if(!(E&(1<<j)))J++;}
   for(let d=r-k;d<=r;d++){const R=d>0n?d:1n,active=d===0n||cmp(h,[1n,d])<=0?1n:0n;if(d>0n&&cmp(l,[1n,d])<0&&cmp(h,[1n,d])>0)throw Error("wall");
    const a=D*(3n*active*d*d*R+8n*(J+k*(d-r+k))),b=-6n*D*active*d*R-R*Q,c=3n*D*active*R;
    if(poly(a,b,c,l,h)[0]<0n)throw Error("row budget");patterns++;}
  }
  for(let i=0;i<rn;i++){
   if(!dis){if(12n*D*ys[i]>12n*D*q[i]-q[i]*q[i])throw Error("continuous dual");budgets++;continue;}
   if(ys[i]>3n*D)throw Error("degree zero");budgets++;
   for(let d=1n;d<=r;d++){const cut=[1n,d];
    if(cmp(l,cut)<=0&&poly(3n*D*d*d,d*(q[i]-6n*D),3n*D-ys[i],l,min(cut,h))[0]<0n)throw Error("integer row active");
    if(cmp(h,cut)>=0&&poly(0n,d*q[i],-ys[i],max(l,cut),h)[0]<0n)throw Error("integer row inactive");budgets++;}
  }
  const g=rat(l[0]*ys.reduce((s,x)=>s+x,0n)-l[1]*D,l[1]*D);
  if(g[0]<0n)throw Error("objective");gap=gap===null?g:min(gap,g);charts++;last=h;
 }
 if(cmp(last,[1n,2n])!==0)throw Error("incomplete");
 return {opposite_weights:dis?"integer_multiples_of_w":"arbitrary_at_least_w",maximum_t_over_w:dis?"23/5":"87/20",charts,prefix_pattern_degree_budgets:patterns,opposite_mass_duals:budgets,minimum_exact_margin:gap.map(String)};
}

const packets = JSON.parse(readFileSync(new URL("./lattice-prefix-charts.json", import.meta.url), "utf8"));
console.log(JSON.stringify(packets.map(verifyLattice), null, 2));
