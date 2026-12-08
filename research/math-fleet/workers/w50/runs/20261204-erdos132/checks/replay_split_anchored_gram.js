const replay = function(){
 const assert=(x,m)=>{if(!x)throw Error(m)},N=2**26,M=256,mod=x=>(x%N+N)%N;
 let root=0;for(let m=2;m<N;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
 const val=x=>{assert(x>0,"zero valuation");let k=0;while(x%2===0){x/=2;k++}return k};
 let seed=0x5e32da7b;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const S={configurations:0,normChecks:0,nearTerminalLabels:0,gramTests:0,anchorCompatibilityTests:0,actualFourNeighborChecks:0,triangleCertificates:0,jointCertificates:0,newCertificates:0,strictDegreeImprovements:0,failures:0};
 const gram=(d,u,v,w)=>{S.gramTests++;let [D,U,V,W]=[d,u,v,w].map(BigInt);return D*(2n*(U*V+U*W+V*W)-U*U-V*V-W*W)===U*V*W};
 const projection=(D,U,V,W,X,Y,Z)=>{let [t,u,v,w,x,y,z]=[2*D,U,V,W,X,Y,Z].map(BigInt);return (t*t-(t-u)**2n)*(t*(t-z)-(t-v)*(t-w))===(t*(t-x)-(t-u)*(t-v))*(t*(t-y)-(t-u)*(t-w))};
 function bound(A,pair,tri){let best=0;function rec(B,C){best=Math.max(best,C.length);while(B.length&&C.length+B.length>best){let x=B[0];B=B.slice(1);if(C.some(y=>!pair(x,y).length))continue;let pass=true;for(let i=0;i<C.length&&pass;i++)for(let j=i+1;j<C.length;j++)if(!tri(x,C[i],C[j])){pass=false;break}if(pass)rec(B.filter(y=>pair(x,y).length),[...C,x])}}rec(A,[]);return best}
 function joint(A,pair,D,upper){
 let best=1;
 for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
 const a=A[i],b=A[j],AB=pair(a,b);if(AB.length)best=Math.max(best,2);
 for(const U of AB){if(U>=4*D)continue;
 const options=A.filter(c=>c!==a&&c!==b).map(c=>({c,o:pair(a,c).flatMap(V=>pair(b,c).filter(X=>gram(D,U,V,X)).map(X=>({c,V,X})))})).filter(z=>z.o.length);
 function rec(B,C){best=Math.max(best,2+C.length);if(best>=upper)return;
 while(B.length&&2+C.length+B.length>best){const z=B[0];B=B.slice(1);for(const o of z.o){if(C.every(q=>pair(q.c,o.c).some(Z=>{S.anchorCompatibilityTests++;return projection(D,U,q.V,o.V,q.X,o.X,Z)}))){rec(B,[...C,o]);if(best>=upper)return}}}}
 rec(options,[]);if(best>=upper)return upper;
 }}
 return Math.min(best,upper);
 }
 function run(A){
 const n=A.length,R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]),E=Array.from({length:n},()=>Array(n)),L=new Map,G=new Map;
 let amin=Infinity,bmin=Infinity,K=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=A[i][0]-A[j][0],b=A[i][1]-A[j][1],d=a*a+a*b+2*b*b,dx=mod(R[j][0]-R[i][0]),dy=mod(R[j][1]-R[i][1]),l=val(dx),rr=val(dy);assert(l+rr===val(d),"norm");assert(l+8<=26,"precision");amin=Math.min(amin,l);bmin=Math.min(bmin,rr);K=Math.max(K,l+rr);E[i][j]={d,l,r:rr,dx};E[j][i]={d,l,r:rr,dx:mod(-dx)};S.normChecks++}
 K-=amin+bmin;let unit=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const e=E[i][j],k=e.l+e.r-amin-bmin,u=e.d/2**(e.l+e.r);for(const f of [e,E[j][i]]){f.k=k;f.a=e.l-amin;f.tag=M*f.a+f.dx/2**f.l%M;f.u=u}if(!L.has(e.d))L.set(e.d,{k,u,tags:new Set,m:0,stars:new Map});const z=L.get(e.d);z.m++;for(const [x,y] of [[i,j],[j,i]]){z.tags.add(E[x][y].tag);if(!z.stars.has(x))z.stars.set(x,[]);z.stars.get(x).push(y)}if(!G.has(k))G.set(k,new Map);G.get(k).set(e.d,u);if(k===0)unit=Math.max(unit,e.d)}
 assert(unit>0&&L.get(unit).m<=n,"unit");let c0=false,c1=false;
 for(const [D,z] of L){const {k,u,tags,m}=z;if(k<=0||k<K-1)continue;S.nearTerminalLabels++;
 const P=new Map,H=new Map,T=[...tags];const pair=(a,b)=>{if(a>b)[a,b]=[b,a];let key=a+","+b;if(P.has(key))return P.get(key);const aa=Math.floor(a/M),bb=Math.floor(b/M),x=a%M,y=b%M,delta=bb-aa;let out=[];if(delta>0){const pow=delta>=8?0:2**delta;for(const [W,w] of (G.get(k-delta)||new Map)){if(W>4*D)continue;if((w*x*y-u*(2*pow*x*y-pow*pow*y*y-x*x))%M===0)out.push(W)}}P.set(key,out);return out};
 const tri=(a,b,c)=>{const t=[a,b,c].sort((x,y)=>x-y),key=t.join(",");if(H.has(key))return H.get(key);let yes=false;outer:for(const U of pair(t[0],t[1]))for(const V of pair(t[1],t[2]))for(const W of pair(t[0],t[2]))if(gram(D,U,V,W)){yes=true;break outer}H.set(key,yes);return yes};
 const h=bound(T,pair,tri),j=joint(T,pair,D,h);assert(j<=h,"joint monotonic");
 if(j<h)S.strictDegreeImprovements++;
 assert(2*m<=n*j,"degree bound");
 if(h<=2)c0=true;if(j<=2)c1=true;
 for(const [i,ns] of z.stars){assert(ns.length<=j,"actual star");for(let a=0;a<ns.length;a++)for(let b=a+1;b<ns.length;b++){assert(pair(E[i][ns[a]].tag,E[i][ns[b]].tag).includes(E[ns[a]][ns[b]].d),"actual pair");for(let c=b+1;c<ns.length;c++)for(let d=c+1;d<ns.length;d++){const [A,B,C,F]=[ns[a],ns[b],ns[c],ns[d]];assert(projection(D,E[A][B].d,E[A][C].d,E[A][F].d,E[B][C].d,E[B][F].d,E[C][F].d),"actual rank projection");S.actualFourNeighborChecks++}}}
 }
 if(c0)S.triangleCertificates++;if(c1){S.jointCertificates++;assert([...L.values()].filter(z=>z.m<=n).length>=2,"two rare");if(!c0)S.newCertificates++}S.configurations++;
 }
 const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
 for(let t=0;t<10000;t++){const n=5+rand(24),A=[],seen=new Set;while(A.length<n){let a=rand(37)-18,b=rand(37)-18;if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}run(A)}
 const baseline={...S};
 const mul=([a,b],[c,d])=>[a*c-2*b*d,a*d+b*c+b*d],pow=(z,k)=>{let v=[1,0];for(let j=0;j<k;j++)v=mul(v,z);return v};
 let circleCases=0;
 for(let k=3;k<=12;k++){let A=[[0,0]];for(let j=0;j<=k;j++)A.push(mul(pow([0,1],j),pow([1,-1],k-j)));run(A);circleCases++}
 const syntheticTags=[0,1,2,3],syntheticPair=()=>[3];assert(joint(syntheticTags,syntheticPair,1,4)===3,"synthetic inconsistent four clique");
 return {baseline,stress:{circleCases,additionalNormChecks:S.normChecks-baseline.normChecks,additionalFourNeighborChecks:S.actualFourNeighborChecks-baseline.actualFourNeighborChecks,syntheticTriangleClique:4,syntheticJointBound:3},total:S};
};
console.log(JSON.stringify(replay(),null,2));
