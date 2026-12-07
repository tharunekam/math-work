const sm=xs=>xs.reduce((a,v)=>a+v,0n);
function row(p,b,X){const A=sm(p),B=sm(b),U=X.map(rr=>sm(rr.map((v,j)=>v*b[j]))),col=b.map((_,j)=>sm(p.map((v,i)=>v*X[i][j]))),
 W=sm(p.map((v,i)=>v*U[i])),A2=A*A,B2=B*B,V=A*sm(p.map((v,i)=>v*U[i]*U[i]))-W*W,
 Vb=B*sm(b.map((v,j)=>v*col[j]*col[j]))-W*W, f=U.map(v=>A*v-W),t=X.map((rr,i)=>rr.map((v,j)=>A*B*v-A*U[i]-B*col[j]+W));
 if(t.some(rr=>sm(rr.map((v,j)=>v*b[j]))!==0n)||b.some((_,j)=>sm(p.map((v,i)=>v*t[i][j]))!==0n))throw Error("not doubly centered");
 const tau=sm(p.map((v,i)=>v*sm(b.map((z,j)=>z*t[i][j]**2n))));
 if(tau!==A*B*(W*(A*B-W)-V-Vb))throw Error("interaction trace");
 const dist=p.map((_,i)=>p.map((_,j)=>sm(b.map((v,k)=>X[i][k]===X[j][k]?0n:v)))),
 y=dist.map(rr=>sm(rr.map((v,j)=>v*p[j]))),S=sm(p.map((v,i)=>v*y[i]));let H=0n,L=0n,F=0n,cross=0n;
 for(let i=0;i<p.length;i++)for(let j=0;j<p.length;j++){
   const w=p[i]*p[j],s=dist[i][j],D=A2*s-A*y[i]-A*y[j]+S,G=sm(b.map((v,k)=>v*t[i][k]*t[j][k]));
   if(B2*D!==-2n*(B*f[i]*f[j]+G))throw Error("interaction Gram matrix");
   H+=w*s*s;L+=w*D*D;F+=w*G*G;cross+=w*f[i]*f[j]*G;
 }
 if(cross!==sm(b.map((v,j)=>v*sm(p.map((x,i)=>x*f[i]*t[i][j]))**2n)))throw Error("cross trace");
 if(L!==A2*A2*H-A2*S*S-2n*A*sm(p.map((v,i)=>v*(A*y[i]-S)**2n)))throw Error("orthogonal energy");
 const rank=BigInt(Math.min(p.length-1,b.length-1));
 if(rank*F<tau*tau||rank*B2*B2*L<4n*rank*A2*B2*V*V+4n*tau*tau)throw Error("rank lower bound");
 return {common:F,tau,cross,variance:V,A,B,S,H,W};}
const out={graphs:0,positiveVariance:0,positiveCenteredTrace:0,positiveGramCross:0,pooledBounds:0,nonzeroDegreeCharge:0};
for(const [a,b] of [[2,2],[2,3],[3,2],[3,3],[3,4]])for(let s=0;s<5;s++){
 const p=Array.from({length:a},(_,i)=>BigInt(1+(s+2*i+i*s)%5)),q=Array.from({length:b},(_,i)=>BigInt(1+(2*s+3*i+i*s)%6));
 for(let m=0;m<1<<(a*b);m++){const X=p.map((_,i)=>q.map((_,j)=>BigInt((m>>(i*b+j))&1)));
 const x=row(p,q,X),y=row(q,p,q.map((_,j)=>p.map((_,i)=>1n-X[i][j])));
 if(x.common!==y.common||x.tau!==y.tau)throw Error("two-sided centered interaction");out.graphs++;const A=x.A,B=y.A,P=A*B,r=BigInt(Math.min(a-1,b-1)),va=x.variance,vb=y.variance,ss=P-2n*x.W;
 for(const w of [1n,2n,3n]){const d=4n,W=d-w,c=w*va*va+W*vb*vb,
 gap=w*(A*A*x.H-x.S*x.S)*B*B+W*(B*B*y.H-y.S*y.S)*A*A;
 if((gap-4n*c)*r*P*P*(va+vb)<4n*d*x.tau*x.tau*(va+vb)+2n*ss*ss*c*r*P*P)throw Error("cross-adjusted degree charge");
 out.pooledBounds++;out.nonzeroDegreeCharge+=Number(ss!==0n&&c>0n);}

 out.positiveVariance+=Number(x.variance>0n||y.variance>0n);out.positiveCenteredTrace+=Number(x.tau>0n);out.positiveGramCross+=Number(x.cross>0n||y.cross>0n);
 }}console.log(JSON.stringify(out,null,2));
