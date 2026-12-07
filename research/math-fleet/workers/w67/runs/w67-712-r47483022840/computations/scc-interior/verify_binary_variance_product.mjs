const sum=xs=>xs.reduce((a,v)=>a+v,0n);
function check(p,q,X){const a=p.length,b=q.length,A=sum(p),B=sum(q),P=A*B,U=X.map(row=>sum(row.map((x,j)=>x*q[j]))),v=q.map((_,j)=>sum(p.map((w,i)=>w*X[i][j]))),W=sum(p.map((w,i)=>w*U[i]));
 const f=U.map(u=>A*u-W),g=v.map(u=>B*u-W),VA=A*sum(p.map((w,i)=>w*U[i]**2n))-W**2n,VB=B*sum(q.map((w,j)=>w*v[j]**2n))-W**2n;
 const t=X.map((row,i)=>row.map((x,j)=>P*x-A*U[i]-B*v[j]+W)),l=X.map((row,i)=>row.map((x,j)=>(P*x+A*U[i]+B*v[j]-W-P)*t[i][j]));
 const top=P+W>2n*P-W?P+W:2n*P-W,r=l.map(row=>sum(row.map((x,j)=>q[j]*x))),c=q.map((_,j)=>sum(p.map((w,i)=>w*l[i][j]))),m=sum(p.map((w,i)=>w*r[i]));
 let norm=0n,project=0n,tau=0n;
 for(let i=0;i<a;i++)for(let j=0;j<b;j++){const y=P*l[i][j]-A*r[i]-B*c[j]+m,w=p[i]*q[j],x=l[i][j];
  if(y!==-2n*P*f[i]*g[j])throw Error("binary interaction projection");
  norm+=w*x*x;project+=w*y*y;tau+=w*t[i][j]*t[i][j];}
 if(project>P*P*norm||norm>top*top*tau||tau*top*top<4n*P*VA*VB)throw Error("variance product");
 return VA*VB>0n;}
const report={graphs:0,bothDegreeVariancesPositive:0};
for(const [a,b] of [[2,2],[2,3],[3,2],[3,3],[3,4]])for(let s=0;s<5;s++){
 const p=Array.from({length:a},(_,i)=>BigInt(1+(s+2*i+i*s)%5)),q=Array.from({length:b},(_,i)=>BigInt(1+(2*s+3*i+i*s)%6));
 for(let m=0;m<1<<(a*b);m++){const X=p.map((_,i)=>q.map((_,j)=>BigInt((m>>(i*b+j))&1)));report.graphs++;report.bothDegreeVariancesPositive+=Number(check(p,q,X));}}
console.log(JSON.stringify(report,null,2));
