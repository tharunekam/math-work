function audit(R){
 const cube=x=>x*x*x,abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let t=a%b;a=b;b=t}return a};
 const F=(n,d=1n)=>{if(!d)throw Error("zero denominator");let g=gcd(n,d)*(d<0n?-1n:1n);return[n/g,d/g]},add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>F(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]),div=(a,b)=>F(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],fc=a=>F(cube(a[0]),cube(a[1])),key=a=>a.join("/"),one=F(1n);
 function icbrt(n){if(n<2n)return n;let lo=0n,hi=1n<<BigInt(Math.ceil(n.toString(2).length/3));while(hi-lo>1n){let m=(hi+lo)/2n;if(cube(m)>n)hi=m;else lo=m}return lo}
 function iscube(n){return n>=0n&&cube(icbrt(n))===n}
 function plus(P,Q){if(!P)return Q;if(!Q)return P;let [x,y]=P,[u,v]=Q;if(eq(x,u)&&add(y,v)[0]===0n)return null;let l=eq(x,u)?div(mul(F(3n),mul(x,x)),mul(F(2n),y)):div(sub(v,y),sub(u,x));let z=sub(sub(mul(l,l),x),u);return[z,sub(mul(l,sub(x,z)),y)]}
 function neg(P){return P?[P[0],F(-P[1][0],P[1][1])]:null}
 function multiples(P,N){let M=[null,P];for(let i=2;i<=N;i++)M.push(plus(M[i-1],P));return i=>i<0?neg(M[-i]):M[i]}
 function toW(a,b,c,D){return[F(12n*D*c,a+b),F(36n*D*(a-b),a+b)]}
 function back(P,D){let [x,y]=P;let den=mul(F(6n),x);return[div(add(F(36n*D),y),den),div(sub(F(36n*D),y),den)]}
 let graph=new Map(),val=new Map(),old=new Set(),E=new Set(),centers=new Set(),classes=[],pointCount=0,positive=0,edgeChecks=0;
 const edgeKey=(a,b)=>a<b?a+"|"+b:b+"|"+a;
 function insert(x,y,z,isOld){if([x,y,z].some(a=>a[0]<=0n)||new Set([one,x,y,z].map(key)).size!==4)return; if(!eq(sub(add(fc(x),fc(y)),one),fc(z)))throw Error("edge identity");edgeChecks++;let a=key(x),b=key(y),k=edgeKey(a,b);if(isOld)old.add(k);E.add(k);for(let [i,j,v] of [[a,b,x],[b,a,y]]){val.set(i,v);if(!graph.has(i))graph.set(i,new Set());graph.get(i).add(j)}}
 let rankReceipts=0;
 // Each rank receipt gives the original cross-leaf seed; check all doubling certificates separately.
 for(let r of R.rank2){let [a,b]=r.center.split("/").map(BigInt),D=BigInt(r.D),[u,v,c]=r.Q.map(BigInt);if(D!==cube(b)-cube(a)||cube(u)+cube(v)!==D*cube(c))throw Error("seed");if(iscube(432n*D*D))throw Error("rational 2-torsion");centers.add(r.center);let d=abs(D);if(!classes.some(e=>{let g=gcd(e,d);return iscube(e/g)&&iscube(d/g)}))classes.push(d);
 let P=toW(b,-a,1n,D),Q=toW(u,v,c,D),M=multiples(P,R.N),L=multiples(Q,R.N);
 for(let h=0;h<3;h++){let p=r.primes[h],pp=BigInt(p),m=x=>Number((x%pp+pp)%pp),mod=x=>(x%p+p)%p,inv=x=>{for(let y=1;y<p;y++)if(mod(x*y)===1)return y;throw Error("inverse")},reduce=q=>q===null||q.some(x=>m(x[1])===0)?null:q.map(x=>mod(m(x[0])*inv(m(x[1])))),s=q=>q===null?"O":q.join("/");
 let test=reduce([P,Q,plus(P,Q)][h]);if(!test)throw Error("zero certificate");if(m(6n*D)===0)throw Error("bad prime");let doubles=new Set(["O"]),B=m(-432n*D*D);
 for(let x=0;x<p;x++)for(let y=1;y<p;y++)if(mod(y*y-x*x*x-B)===0){let l=mod(3*x*x*inv(mod(2*y))),z=mod(l*l-2*x);doubles.add(s([z,mod(l*(x-z)-y)]))}
 if(doubles.has(s(test)))throw Error("double certificate");rankReceipts++}
 let x=F(a,b);insert(x,F(u,b*c),F(-v,b*c),true);
 for(let i=-R.N;i<=R.N;i++)for(let j=-R.N;j<=R.N;j++){if(i<0||(!i&&j<=0))continue;let T=plus(M(i),L(j));pointCount++;if(!T)continue;let [w,z]=back(T,D);if(!eq(add(fc(w),fc(z)),F(D)))throw Error("Weierstrass inverse");if(w[0]*z[0]>=0n)continue;positive++;let [y,t]=w[0]>0n?[w,F(-z[0],z[1])]:[z,F(-w[0],w[1])];insert(x,div(y,F(b)),div(t,F(b)),false)}
 }
 let tested=0,oldWedges=0,nonpositive=0,triangles=[];
 // Independent exact rational cube test on every wedge, without modular screening.
 for(let [center,neighbors] of graph){let ns=[...neighbors];for(let j=0;j<ns.length;j++)for(let k=j+1;k<ns.length;k++){let a=ns[j],b=ns[k];if(old.has(edgeKey(center,a))&&old.has(edgeKey(center,b))){oldWedges++;continue}tested++;let n=sub(add(fc(val.get(a)),fc(val.get(b))),one);if(n[0]<=0n){nonpositive++;continue}if(iscube(n[1])&&iscube(n[0]))triangles.push([center,a,b])}}
 let out={centers:centers.size,distinctTwistCubeClasses:classes.length,rankReceipts,pointCount,positive,edgeChecks,vertices:graph.size,edges:E.size,oldEdges:old.size,tested,oldWedges,nonpositive,triangles};
 for(let [actual,expected] of [[out.centers,R.seeds],[pointCount,R.points],[positive,R.positive],[out.vertices,R.vertices],[out.edges,R.edges],[out.oldEdges,R.oldEdges],[tested,R.wedges],[oldWedges,R.oldWedges],[triangles.length,R.triangles.length]])if(actual!==expected)throw Error("count mismatch "+actual+" "+expected);
 return out
}
const fs=require('fs');console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(process.argv[2]))),null,2));
