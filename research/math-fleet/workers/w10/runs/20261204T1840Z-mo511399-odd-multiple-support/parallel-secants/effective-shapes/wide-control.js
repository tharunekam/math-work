function wideControl(){
 const A=[287n,301n,521855n],B=[1247n,2501n,14455n],sum=x=>x[0]+x[1]+x[2],v=x=>x[0]*x[1]+x[1]*x[2]+x[2]*x[0],w=x=>x[0]*x[1]*x[2];
 const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r;}return a<0n?-a:a;};
 if(w(A)!==w(B))throw Error("unequal products");const W=w(A),ds=sum(B)-sum(A),dv=v(B)-v(A),g=gcd(ds,dv);
 let N=-dv/g,D=ds/g;if(D<0n){D=-D;N=-N;}const marks=[...A,...B],other=marks.map(x=>D*x+N),h=other.reduce(gcd);
 if(!other.some(x=>x<0n)||!other.some(x=>x>0n)||marks.reduce(gcd)!==1n)throw Error("translated orientation");
 const out={offset:[String(N),String(D)],otherNormalized:other.map(x=>String(x/h)),W:String(W),deltaV:String(dv),deltaS:String(ds),positiveDivisors:0,integralC:0,slopePairs:0,split:[]},abs=dv<0n?-dv:dv;
 for(let j=1n;j*j<=abs;j++){if(abs%j)continue;for(const n of(j*j===abs?[j]:[j,abs/j])){out.positiveDivisors++;const num=n*n-1n;if(num<=0n||num%W)continue;const C=num/W;out.integralC++;
  const dnum=-C*dv,snum=-2n*n*ds;if(dnum%(2n*n)||snum%dv)continue;const dm=dnum/(2n*n),sm=snum/dv;if((sm-dm)%2n)continue;
  const m1=(sm-dm)/2n,m2=(sm+dm)/2n,aa=C*v(A)+2n*n*m1,bb=m1*m1-C*sum(A);if(aa!==C*v(B)+2n*n*m2||bb!==m2*m2-C*sum(B))throw Error("secants");out.slopePairs++;
  for(let a=1n;a*a*a<=C;a++){if(C%a)continue;for(let b=a;b*b<=C/a;b++){if(C%(a*b))continue;const c=C/(a*b);if(a+b+c!==aa||a*b+b*c+c*a!==bb)continue;
   const ys=marks.map((x,i)=>{let y=(i<3?m1:m2)*x+n;if((1n+a*x)*(1n+b*x)*(1n+c*x)!==y*y)throw Error("square");return String(y<0n?-y:y);});out.split.push({abc:[a,b,c].map(String),m1:String(m1),m2:String(m2),n:String(n),ys});
  }}
 }}return out;
}
if(require.main===module)console.log(JSON.stringify(wideControl(),null,2));
