function certify_extremal_levels(last=180){
 const A=[3n,1n,1n,0n],D=[2n,1n,1n,0n],E=[4n,1n,1n,0n],I=[1n,0n,0n,1n];
 const mul=([a,b,c,d],[p,q,r,s])=>[a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s],tr=x=>x[0]+x[3],pow=(x,t)=>{let v=I;for(let i=0;i<t;i++)v=mul(v,x);return v;};
 function candidate(r){const k=Math.floor(r/4),e=r%4;return tr(e===0?pow(A,k):e===1?mul(E,pow(A,k-1)):e===2?mul(pow(D,2),pow(A,k-1)):mul(D,pow(A,k)));}
 function less(u,v){if(!(u<v))throw Error('rational gate '+u+' >= '+v);}
 const delta=(num,den,a)=>[BigInt(num)*250n**BigInt(a+1),BigInt(den)*337n**BigInt(a+1)];
 const low=337n,den=250n;
 // 337/250 < alpha < 13481/10000 follows by the zero of x^8-3x^4-1.
 function alg(x,y){return x**8n-3n*x**4n*y**4n-y**8n;}
 less(alg(337n,250n),0n);less(0n,alg(13481n,10000n));
 const f=delta(2415,1000,2),g=delta(4237,1000,4),one=delta(1619,1000,1),five=delta(5193,1000,5);
 function bad(a,b){less(1000n*a,945n*b);}
 bad(f[0]**4n,f[1]**4n);bad(f[0]*g[0],f[1]*g[1]);bad(g[0]**2n,g[1]**2n);bad(...one);bad(...five);
 for(const [k,p] of [[1,1619],[2,2415],[4,4237],[5,5193]])less(0n,BigInt(p)**2n-BigInt(k*1000*p)-1000000n);
 for(let r=16;r<24;r++)less(946n*13481n**BigInt(r),1000n*candidate(r)*10000n**BigInt(r));
 less(1000n*den**24n,low**24n);
 const eq=(x,y)=>{if(x!==y)throw Error('identity');};
 for(let r=16;r<=last;r++){eq(candidate(r+8),3n*candidate(r+4)+candidate(r));if(r%4===1){const k=(r-1)/4;eq(candidate(r),tr(mul(pow(D,3),pow(A,k-2))));}}
 // Check all small gap allocations directly as an independent regression for
 // the exact general three-cluster identity used in the proof.
 for(let l=0;l<20;l++)for(let i=0;i<=l;i++)for(let j=0;j<=l-i;j++){let k=l-i-j;
  const X=pow(A,i),Y=pow(A,j),Z=pow(A,k),sp=tr(mul(mul(mul(mul(mul(D,X),D),Y),D),Z));
  const w=tr(mul(pow(D,3),pow(A,l)))-sp,det=2n*(X[0]*Y[1]*Z[1]+Y[0]*X[1]*Z[1]+Z[0]*X[1]*Y[1])-4n*X[1]*Y[1]*Z[1];
  eq(w,det);if(w<0n||((w===0n)!==([i,j,k].filter(x=>x>0).length<=1)))throw Error('nonclustering');}
 return {arithmetic:'all rational and integer gates passed',extremal_levels:Array.from({length:last-23},(_,i)=>({radius:i+24,n:candidate(i+24).toString(),principal_systole:2*(i+24)}))};
}

console.log(JSON.stringify(certify_extremal_levels(150),null,2));
