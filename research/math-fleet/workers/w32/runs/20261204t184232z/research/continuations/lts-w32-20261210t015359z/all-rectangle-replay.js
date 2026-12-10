function replay(base,overlays,fresh){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b!==0n){let t=a%b;a=b;b=t}return a};
 const norm=z=>z[0]**2n+z[1]**2n, mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],sum=(a,b)=>[a[0]+b[0],a[1]+b[1]],conj=a=>[a[0],-a[1]],zero=a=>a[0]===0n&&a[1]===0n,eq=(a,b)=>zero(sub(a,b));
 const round=(a,b)=>a<0n?-((-a+b/2n)/b):(a+b/2n)/b;
 const gdiv=(a,b)=>{let v=mul(a,conj(b)),n=norm(b);if(v.some(x=>x%n!==0n))throw Error("not exact Gaussian quotient");return v.map(x=>x/n)};
 const ggcd=(a,b)=>{while(!zero(b)){let v=mul(a,conj(b)),n=norm(b),q=v.map(x=>round(x,n)),t=sub(a,mul(q,b));if(norm(t)>=n)throw Error("Euclidean step");a=b;b=t}return a};
 const assert=(x,m)=>{if(!x)throw Error(m)};
 let results=[],pairs=0,tagTests=0,rectTests=0,cleanChecks=0,dirtyChecks=0;
 for(let c of base){
 let {k,scale,ps}=c,n=k*k,q=BigInt(c.q),cap=BigInt(c.best.radius),old=overlays.find(x=>x.k===k&&x.scale===scale),newest=fresh.find(x=>x.k===k&&x.scale===scale);
 let roots=ps.map(p=>{let a=1;while(a*a<p&&!Number.isInteger(Math.sqrt(p-a*a)))a++;let z=Math.sqrt(p-a*a);let root=0;while((a+root*z)%p!==0)root++;assert((root*root+1)%p===0,"root");return BigInt(root)});
 let cases=[["control",c.control,c.base.K],["one-point",c.A,c.best.K],...(old?[["vector-overlay",old.A,old.K]]:[]),["norm-overlay",newest.A,newest.K]];
 for(let [kind,coords,expect] of cases){
 const A=coords.map(x=>x.map(BigInt)),B=A.map(x=>x.map(y=>-y)),key=x=>x.join(","),aSet=new Set(A.map(key)),bSet=new Set(B.map(key));
 assert(A.length===n&&aSet.size===n&&bSet.size===n&&A.every(x=>!bSet.has(key(x))),"balanced/disjoint");
 let max=A.reduce((m,x)=>norm(x)>m?norm(x):m,0n);assert(max===cap,"radius");
 for(let i=0;i<n;i++)for(let t=0;t<ps.length;t++){tagTests++;assert(((A[i][0]+roots[t]*A[i][1])%BigInt(ps[t])===0n)===(t!==Math.floor(i/k)&&t!==k+i%k),"Gaussian fingerprint")}
 let D=new Map(),g=0n,V=new Set(),cleanEdges=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++){pairs++;let x=A[i][0]-B[j][0],y=A[i][1]-B[j][1],z=x*x+y*y;assert(z>0n,"zero label");V.add(`${x},${y}`);D.set(z,(D.get(z)||0)+1);g=gcd(g,z);let clean=true;for(let t=0;t<ps.length;t++){let omit=[Math.floor(i/k),Math.floor(j/k),k+i%k,k+j%k].includes(t),p=BigInt(ps[t]);assert(omit||z%p===0n,"coverage");if((z%p!==0n)!==omit)clean=false}if(clean)cleanEdges++}
 assert(D.size===expect&&g===1n,"palette/gcd");
 let vector=0,normOnly=0,normOnlyClean=0,belowVectorActual=0,belowVectorClean=0,cleanBudget=[],nonunitBelow=0;
 for(let i=0;i<k;i++)for(let u=i+1;u<k;u++)for(let j=0;j<k;j++)for(let v=j+1;v<k;v++){
 rectTests++;let [a,b,c,d]=[A[i*k+j],A[i*k+v],A[u*k+j],A[u*k+v]],s=sum(a,d),t=sum(b,c),label=norm(s);
 if(label!==norm(t))continue;
 let same=eq(s,t),clean=ps.every((p,l)=>(label%BigInt(p)!==0n)===[i,u,k+j,k+v].includes(l));
 let row=BigInt(ps[i])*BigInt(ps[u]),col=BigInt(ps[k+j])*BigInt(ps[k+v]),m=q/(row*col),cost=q/row+q/col,below=cost>4n*cap;
 if(same){vector++;assert(!below,"vector bound")}else{normOnly++;if(below)belowVectorActual++;if(clean){normOnlyClean++;if(below)belowVectorClean++}}
 // No clean assumption: both zero-side equalities would force a common Gaussian prime.
 const G=ggcd(s,t),U=gdiv(s,G),W=gdiv(t,G),den=norm(U);
 assert(den===norm(W)&&den>0n&&norm(ggcd(U,W))===1n,"Gaussian reduction");
 assert(label%m===0n&&label/m%den===0n,"denominator divisor");
 let aa=mul(W,a),bb=mul(U,b),cc=mul(U,c),dd=mul(W,d);
 assert(eq(sum(aa,dd),sum(bb,cc)),"rotated parallelogram");
 let side1=norm(sub(aa,cc)),side2=norm(sub(aa,bb));
 assert(side1>0n&&side2>0n&&side1%(q/row)===0n&&side2%(q/col)===0n,"nonzero ideal side factors");
 assert(cost<=side1+side2&&side1+side2<=4n*den*cap&&den*m<=label&&label<=4n*cap&&cost*m<=16n*cap*cap,"rotated budget");if(clean)cleanChecks++;else dirtyChecks++;
 if(!same){if(below){assert(den>1n,"nonunit below vector threshold");nonunitBelow++}cleanBudget.push({clean,ids:[i*k+j,i*k+v,u*k+j,u*k+v],den:String(den),label:String(label),commonNorm:String(m),side1:String(side1),side2:String(side2),sideCost:String(cost),belowVector:below})}
 }
 if(kind==="norm-overlay"){assert(vector===newest.vector&&normOnly===newest.normOnly&&normOnlyClean===newest.normOnlyClean&&belowVectorActual===newest.belowVectorActual,"rectangle counters")}
 results.push({k,scale,kind,n,K:D.size,V:V.size,cleanEdges,vector,normOnly,normOnlyClean,belowVectorActual,belowVectorClean,nonunitBelow,cleanBudget,maxOrderedMultiplicity:Math.max(...D.values()),cap:String(cap)})
 }
 }
 return {pairs,tagTests,rectTests,cleanChecks,dirtyChecks,results};
}
const base=require('../lts-w32-20261210t005200z/equal-radius-search.json');
const overlays=require('../lts-w32-20261210t005200z/rectangle-overlay.json');
const fresh=require('./norm-rectangle.json');
console.log(JSON.stringify(replay(base,overlays,fresh),null,2));
