// Exact finite incidence audit for DIVISIBLE-DEFICITS.md.
const norm=v=>{const a=v.find(x=>x!==0);return v.map(x=>x*a%3).join("")};
const pts=[];for(let i=1;i<243;i++){let x=i,v=[];for(let j=0;j<5;j++){v.push(x%3);x=Math.floor(x/3)}if(v.find(x=>x)!==1)continue;pts.push(v)}
const index=new Map(pts.map((v,i)=>[v.join(""),i]));
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)%3;
const outside=pts.map(v=>pts.map(h=>dot(h,v)!==0));
if(pts.length!==121||outside.some(row=>row.filter(Boolean).length!==81))throw Error("point incidence");
const lines=new Map();for(let i=0;i<121;i++)for(let j=i+1;j<121;j++){
const u=pts[i],v=pts[j],w=[i,j,...[1,2].map(a=>index.get(norm(u.map((x,k)=>(x+a*v[k])%3))))].sort((a,b)=>a-b);
if(new Set(w).size!==4||w.some(x=>x===undefined))throw Error("line");
lines.set(w.join(","),w)}
if(lines.size!==1210)throw Error("line count");
for(const line of lines.values())for(let h=0;h<121;h++){const n=line.filter(i=>!outside[i][h]).length;if(n!==1&&n!==4)throw Error("line hyperplane");}
for(const D of [2,5])if(81*D<=121*3*Math.floor(D/3))throw Error("divisible deficit");
let rows=0,remaining=0;for(let s1=0;s1<=37;s1++)for(let s2=0;s1+2*s2<=37;s2++){const a=37-s1-2*s2;if(a%3)continue;const s3=a/3;
for(let t1=0;t1<=49;t1++)for(let t2=0;t1+2*t2<=49;t2++){const c=49-t1-2*t2;if(c%3)continue;const t3=c/3,ns=s1+s2+s3,nt=t1+t2+t3,U=34-ns-nt;
if(U<2||U>4)continue;for(let e=0;e<=1;e++){rows++;if(3*ns-37>=8&&3*nt-49>=8)remaining++;}}}
if(rows!==90||remaining!==0)throw Error("profile count");
console.log(JSON.stringify({points:121,hyperplanes:121,pointHyperplaneChecks:14641,lines:lines.size,lineHyperplaneChecks:121*lines.size,rows,remaining},null,2));
