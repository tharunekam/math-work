function companions(rows){
 function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){let t=a%b;a=b;b=t;}return a;}
 function rat(a,b=1n){if(b<0n){a=-a;b=-b;}let g=gcd(a,b);return [a/g,b/g];}
 const add=([a,b],[c,d])=>rat(a*d+b*c,b*d), sub=([a,b],[c,d])=>rat(a*d-b*c,b*d),mul=([a,b],[c,d])=>rat(a*c,b*d),div=([a,b],[c,d])=>rat(a*d,b*c);
 const sq=x=>mul(x,x),k=(n,x)=>mul([BigInt(n),1n],x),lcm=(a,b)=>a/gcd(a,b)*b,fmt=v=>v[0]+"/"+v[1];
 function root(n){if(n<0n)return null;if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);while(true){let y=(x+n/x)>>1n;if(y>=x)return x*x===n?x:null;x=y;}}
 function divisors(n){let d=[];for(let i=1n;i*i<=n;i++)if(n%i===0n){d.push(i);if(i*i!==n)d.push(n/i);}return d;}
 const stats={profiles:rows.length,pencils:0,real:0,split:0,spread:0},hits=[],splits=[];
 for(const row of rows){const m=BigInt(row.m),C=BigInt(row.c),n=row.n.map(BigInt),X=row.x.map(BigInt),delta=n[0]-n[1],v=rat(2n*m*delta,C),w=rat(delta*(n[0]+n[1]),C),S=X[0]+X[1]+X[2],V=X[0]*X[1]+X[1]*X[2]+X[2]*X[0];
 for(const theta of[[-1n,1n],[-1n,C]]){stats.pencils++;const l=div(sq(add(k(2n*m,theta),rat(n[0]+n[1]))),rat(C)),P=sub(div(sq(v),k(4,l)),rat(S)),Q=add(rat(V),div(mul(v,add(w,l)),k(2,l)));
  const b=add(P,theta),c=add(Q,mul(theta,b)),disc=sub(sq(b),k(4,c));if(disc[0]<=0n)continue;stats.real++;
  const a0=root(disc[0]),a1=root(disc[1]);if(a0===null||a1===null)continue;stats.split++;const d=rat(a0,a1),E=[theta,div(sub(d,b),rat(2n)),div(sub(k(-1,d),b),rat(2n))].sort(([a,b],[c,d])=>a*d<b*c?-1:1);
  splits.push([row.c,row.m,fmt(theta),E.map(fmt)]);if(new Set(E.map(fmt)).size<3)continue;
  const factor=E.reduce((s,f)=>lcm(s,f[1]),1n),H=E.map(([n,d])=>n*(factor/d)),G=BigInt(row.gap)*factor,span=H[2]-H[0];if(span>=G)continue;
  stats.spread++;if(G>10n**12n)throw Error("large divisor range, factor separately");
  const dv=divisors(G);
  for(const j of dv)for(const h of dv){if(j<=h||(j-h)%span)continue;const db=(j-h)/span,N=j+db*H[0],b=N-db*H[1];if(G%b||gcd(N,db)!==1n)continue;
   const M=lcm(lcm(j,b),h),raw=X.map(t=>db*factor*t-N);if(raw.some(t=>t<=0n||t%M))continue;
   const coeff=[j,b,h].map(z=>M/z),marks=raw.map(z=>z/M),ys=marks.map(x=>root(coeff.reduce((p,z)=>p*(1n+z*x),1n)));
   if(ys.some(x=>x===null))continue;hits.push({coeff:coeff.map(String),marks:marks.map(String),ys:ys.map(String),c:row.c,m:row.m});
  }
 }}
 return {stats,splits,hits};
}
if(require.main===module){
 const {nodalControls}=require("./nodal-gaps.js");
 console.log(JSON.stringify(companions(nodalControls(700).models),null,2));
}
