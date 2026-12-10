/* Exact BigInt experiment. Run: node shared-lines.js */
function experiment(){
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], sc=(a,k)=>a.map(x=>x*k), conj=a=>[a[0],-a[1]], norm=a=>a[0]*a[0]+a[1]*a[1], abs=x=>x<0n?-x:x, mod=(x,m)=>(x%m+m)%m, gcd=(x,y)=>{x=abs(x);y=abs(y);while(y)[x,y]=[y,x%y];return x}, eq=(a,b)=>a[0]===b[0]&&a[1]===b[1], ck=(x,msg)=>{if(!x)throw Error(msg)}, max=(a,b)=>a>b?a:b;
 const div=(a,b)=>{let z=mul(a,conj(b)),d=norm(b);ck(z.every(x=>x%d===0n),"noninteger quotient");return z.map(x=>x/d)};
 const cases=[[[[2,1],[3,2]],2],[[[2,1],[3,2]],4],[[[2,1],[3,2],[10,1]],2],[[[2,1],[3,2],[10,1]],4],[[[2,1],[3,2],[10,1],[10,3]],4],[[[2,1],[3,2],[10,1],[10,3]],8]];
 let out=[];
 for(const [factors,s] of cases)for(const paired of [false,true]){
   let fs=factors.map(a=>a.map(BigInt)), ps=fs.map(norm), Q=ps.reduce((x,y)=>x*y,1n), m=1<<fs.length, S=Q*Q, U=[], L=[];
   for(let h=0;h<m;h++){
     let u=fs.reduce((v,f,i)=>mul(v,h&(1<<i)?f:conj(f)),[1n,0n]);U.push(u);
     if(paired&&h>=m/2){L.push(-L[m-1-h]);continue}
     // Find scalar L+i divisible by U, with exact single valuation at every p.
     // CRT of scalar roots: each local Gaussian factor divides L+i.
     let l=0n,M=1n;
     for(let i=0;i<fs.length;i++){
       let f=h&(1<<i)?fs[i]:conj(fs[i]), prime=ps[i];
       while(!mul([l,1n],conj(f)).every(x=>x%prime===0n))l+=M;
       M*=prime;
     }
     while(ps.some(pr=>norm([l,1n])%(pr*pr)===0n))l+=Q;
     if(!paired) l+=S*BigInt(h+1);
     L.push(l);
   }
   const vals=(h,count)=>Array.from({length:count},(_,j)=>L[h]+(paired&&h>=m/2?-1n:1n)*S*BigInt(j));
   let lmax=L.reduce((v,_,h)=>vals(h,2*s).reduce((v,l)=>max(v,abs(l)),v),0n);
   let T=2n*S;
   let step=T,q=1n+T*T, tries=0;
   while(L.some((_,h)=>vals(h,2*s).some(l=>gcd(l,q)!==1n||gcd(l*l+16n,q)!==1n))){T+=step;q=1n+T*T;tries++}
   ck(T*S>2n*lmax,"stepped separation");
   let W=Q*q, beta=[1n,T], A=[],B=[],groups=[];
   for(let h=0;h<m;h++){
     let u=U[h], ap=[],bp=[];
     for(let l of vals(h,2*s)){
       let a=div([l,q],u);ck(gcd(norm(a),W)===1n,"pin unit");
       let z=sc(mul(u,[l,q]),q); ck(eq(z,sc(mul(mul(u,u),a),q)),"pin form");
       ap.push(A.length);A.push(z);
     }
     for(let l of vals(h,s)){
       let b=div([l+2n*T,q-2n],conj(u)),c=div([l-2n*T,q-2n],conj(u));
       ck(gcd(norm(b),W)===1n&&gcd(norm(c),W)===1n,"target unit");
       ck(norm(b)!==norm(c),"cross radius");
       let z0=mul(u,[(q-2n)*l,q*q+2n*T*l]), z1=mul(u,[(q-2n)*l,q*q-2n*T*l]);
       ck(eq(z0,sc(mul(mul(conj(beta),conj(beta)),b),-Q))&&eq(z1,sc(mul(mul(beta,beta),c),-Q)),"target form");
       bp.push([B.length,B.length+1]);B.push(z0,z1);
     }
     groups.push({ap,bp});
   }
   const n0=A.length;
   let g0=fs.reduce((z,f)=>mul(z,mul(conj(f),conj(f))),mul(conj(beta),conj(beta))),g2=conj(g0);
   A.push(g0);B.push(sc(g2,-1n));
   let all=A.concat(B);ck(new Set(all.map(String)).size===all.length,"disjoint");
   let labels=new Set(), core=new Set(), local=new Set(), G=0n, minPin=A.length,maxMult=0, edges=0, totalRepeat=0;
   let rows=A.map((a,i)=>{let counts=new Map();return B.map((b,j)=>{let d=norm(sub(a,b));ck(d>0n,"zero");labels.add(d);G=gcd(G,d);if(i<n0&&j<n0){ck(d%W===0n&&gcd(d/W,W)===1n,"constant exact gap");core.add(d)}counts.set(d,(counts.get(d)||0)+1);maxMult=Math.max(maxMult,counts.get(d));edges++;return d}).map((d,j,arr)=>{if(j===arr.length-1){minPin=Math.min(minPin,counts.size);totalRepeat+=arr.length-counts.size}return d})});
   let sharing=0, otherSharing=0, checks=0;
   for(let h=0;h<m;h++)for(let [j,k] of groups[h].bp){
     for(let i=0;i<n0;i++){checks++;if(rows[i][j]===rows[i][k]){if(groups[h].ap.includes(i)){sharing++;local.add(rows[i][j])}else otherSharing++}else ck(!groups[h].ap.includes(i),"missing shared pair")}
   }
   ck(otherSharing===0,"type confinement");ck(sharing===m*2*s*s,"sharing count");ck(G===1n,"primitive");
   let X=all.reduce((v,a)=>max(v,norm(a)),0n);ck(X<W**4n,"subperiod");
   let lower=m*(3*s*s+s)/4;
   ck(local.size>=lower,"local lower");if(paired)ck(local.size===lower,"paired exact local");
   // Separate expanded dot-product replay on all mixed edges.
   let replay=new Set(),g2replay=0n;
   for(let a of A)for(let b of B){let d=norm(a)+norm(b)-2n*(a[0]*b[0]+a[1]*b[1]);replay.add(d);g2replay=gcd(g2replay,d)}
   ck(replay.size===labels.size&&g2replay===G&&[...replay].every(x=>labels.has(x)),"replay");
   out.push({smallQRange:q<=8n*lmax*lmax,steppedSeparation:T*S>2n*lmax,primes:ps.map(String),s,paired,n:A.length,K:labels.size,coreK:core.size,localK:local.size,localLower:lower,gcd:String(G),sharing,otherSharing,sharingChecks:checks,edges,minPin,maxMult,totalRepeat,tries,Q:String(Q),T:String(T),q:String(q),L:L.map(String),X:String(X),radiusOverPeriod:Math.sqrt(Number(X))/Number(W*W),A:A.map(a=>a.map(String)),B:B.map(a=>a.map(String))});
 }
 return out;
}
console.log(JSON.stringify(experiment(),null,2));
