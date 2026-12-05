function mixedSearch(A,B){
 const abs=x=>x<0n?-x:x,C=x=>x*x*x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},norm=p=>{let g=p.reduce(gcd,0n);if(!g)throw Error("zero");if(p[2]<0n)g=-g;return p.map(x=>x/g)},O=[1n,-1n,0n],neg=p=>[p[1],p[0],p[2]],eq=(p,q)=>p.every((x,i)=>x===q[i]);
 function add(p,q,D){if(!p[2])return q;if(!q[2])return p;if(eq(p,q)){let [a,b,c]=p;return norm(neg([a*(C(a)+2n*C(b)),-b*(2n*C(a)+C(b)),c*(C(a)-C(b))]))}let u=0n,v=0n;for(let i=0;i<3;i++){let k=i===2?-D:1n;u+=k*p[i]*p[i]*q[i];v+=k*p[i]*q[i]*q[i]}return norm(neg(p.map((x,i)=>-v*x+u*q[i])))}
 function mult(p,D,N){let a=[O,p];for(let n=2;n<=N;n++)a.push(add(a[n-1],p,D));return n=>n<0?neg(a[-n]):a[n]}
 function enumerate(seeds,D,N){const M=seeds.map(p=>mult(p,D,N)),out=new Map();for(let i=0;i<=N;i++)for(let j=-N;j<=N;j++)for(let k=seeds.length===3?-N:0;k<=(seeds.length===3?N:0);k++){let v=[i,j,k],first=v.find(x=>x!==0);if(!first||first<0)continue;let p=add(M[0](i),M[1](j),D);if(seeds.length===3)p=add(p,M[2](k),D);if(C(p[0])+C(p[1])!==D*C(p[2]))throw Error("curve");if(!p[2]||p[0]*p[1]>=0n)continue;let q=p[0]>0n?[p[0],-p[1],p[2]]:[p[1],-p[0],p[2]];out.set(q.join(","),q)}return out}
 const primes=[7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211],tabs=primes.map(p=>{let t=new Uint8Array(p);for(let x=0;x<p;x++)t[x*x*x%p]=1;return t}),res=(x,p)=>Number(x%BigInt(p));
 const ids=new Map(),vertices=[],adj=[],edges=new Map(),sourceEdges=[0,0,0,0],sourceQuartets=[0,0,0,0];let edgeAudits=0;
 function vertex(a,b){let g=gcd(a,b);a/=g;b/=g;let key=a+"/"+b;let i=ids.get(key);if(i!==undefined)return i;i=vertices.length;ids.set(key,i);vertices.push({a,b,ar:primes.map(p=>res(C(a%BigInt(p)),p)),br:primes.map(p=>res(C(b%BigInt(p)),p))});adj.push(new Map());return i}
 function edge(a,b,c,d,mask){let i=vertex(a,b),j=vertex(c,b);if(i===j)throw Error("loop");let key=i<j?i+","+j:j+","+i;let old=edges.get(key)||0;for(let k=0;k<4;k++)if((mask&(1<<k))&&!(old&(1<<k)))sourceEdges[k]++;if(!old){let u=vertices[i],v=vertices[j],den=u.b*v.b,L=C(u.a*v.b)+C(v.a*u.b)-C(den);if(L<=0n||L*C(b)!==C(d)*C(den))throw Error("edge");edgeAudits++}let m=old|mask;edges.set(key,m);adj[i].set(j,m);adj[j].set(i,m)}
 function quartet(w,x,y,z,mask){if(new Set([w,x,y,z].map(String)).size!==4)return;if([w,x,y,z].some(t=>t<=0n)||C(w)+C(z)!==C(x)+C(y))throw Error("quartet");for(let k=0;k<4;k++)if(mask&(1<<k))sourceQuartets[k]++;edge(x,w,y,z,mask);edge(x,z,y,w,mask);edge(w,x,z,y,mask);edge(w,y,z,x,mask)}
 function pair(U,V,mask){quartet(U[0]*V[2],U[1]*V[2],V[0]*U[2],V[1]*U[2],mask)}
 const ar=A.representations.map(r=>({q:[r.u,r.v,r.c].map(BigInt),mask:r.mask}));for(const {q:[u,v,c]} of ar)if(C(u)-C(v)!==152551n*C(c))throw Error("A input");for(let i=0;i<ar.length;i++)for(let j=i+1;j<ar.length;j++){let a=ar[i],b=ar[j];pair(a.q,b.q,1|(((a.mask&b.mask)&6)?2:0))}
 if(sourceEdges[0]!==185440)throw Error("A edge count");
 let br=enumerate([[95n,-23n,1n],[102n,-60n,1n],[134n,-116n,1n]],845208n,3),bOld=new Set(br.keys());for(let p of B.points){let q=p.map(BigInt);if(C(q[0])-C(q[1])!==845208n*C(q[2]))throw Error("B input");br.set(q.join(","),q)}
 let bl=[...br.values()];for(let i=0;i<bl.length;i++)for(let j=i+1;j<bl.length;j++)pair(bl[i],bl[j],8|((bOld.has(bl[i].join(","))&&bOld.has(bl[j].join(",")))?2:0));
 let all=new Map(),seeds=new Set();for(let x=2;x<=240;x++)for(let y=1;y<x;y++){let d=x*x*x-y*y*y;if(!all.has(d))all.set(d,[]);all.get(d).push([x,y])}
 for(let ps of all.values())for(let i=0;i<ps.length;i++)for(let j=i+1;j<ps.length;j++){let q=[...ps[i],...ps[j]].map(BigInt),g=q.reduce(gcd,0n);q=q.map(x=>x/g);let key=q.join(",");if(seeds.has(key))continue;seeds.add(key);let d=C(q[0])-C(q[1]),rs=[...enumerate([[q[0],-q[1],1n],[q[2],-q[3],1n]],d,3).values()];for(let k=0;k<rs.length;k++)for(let l=k+1;l<rs.length;l++)pair(rs[k],rs[l],2)}
 let seed27=0;for(let x=1;x<=60;x++)for(let y=1;y<=60;y++){let a=BigInt(x),b=BigInt(y);if(a===b||gcd(a,b)!==1n)continue;seed27++;let D=C(b)-C(a),P=[b,-a,1n],p=P;for(let n=2;n<=12;n++){p=add(p,P,D);if(C(p[0])+C(p[1])!==D*C(p[2]))throw Error("curve27");if(!p[2]||p[0]*p[1]>=0n)continue;let u=p[0]>0n?p[0]:p[1],v=p[0]>0n?-p[1]:-p[0];quartet(b*p[2],a*p[2],u,v,4)}}
 if(sourceEdges[2]!==30444||seeds.size!==174)throw Error("prior reproduction");
 function root(n){let lo=0n,hi=1n<<BigInt(Math.ceil(n.toString(2).length/3));while(hi-lo>1n){let m=(lo+hi)>>1n;if(C(m)<=n)lo=m;else hi=m}return C(hi)<=n?hi:lo}
 const counts={},triangles=[],perPrime=primes.map(()=>0);let novel=0,reject=0,exact=0,nonpositive=0,samples=0,existing=0,mixedCenters=0,maxDegree=0,totalWedges=0,commonCenters=0;
 for(let i=0;i<adj.length;i++){let nb=[...adj[i]];maxDegree=Math.max(maxDegree,nb.length);totalWedges+=nb.length*(nb.length-1)/2;let union=nb.reduce((m,x)=>m|x[1],0);if((union&1)&&(union&8))commonCenters++;let local=0;
 for(let j=0;j<nb.length;j++)for(let k=j+1;k<nb.length;k++){let [a,m]=nb[j],[b,n]=nb[k];if((m&n&7)!==0)continue;if(!((m|n)&(1|8)))continue;
 novel++;local++;let key=[m,n].sort((x,y)=>x-y).join(",");counts[key]=(counts[key]||0)+1;if(adj[a].has(b))existing++;
 let u=vertices[a],v=vertices[b],f=-1;for(let l=0;l<primes.length;l++){let p=primes[l],r=((u.ar[l]*v.br[l]+v.ar[l]*u.br[l]-u.br[l]*v.br[l])%p+p)%p;if(!tabs[l][r]){f=l;break}}if(f>=0){reject++;perPrime[f]++;samples++}else exact++;
 let den=u.b*v.b,L=C(u.a*v.b)+C(v.a*u.b)-C(den);if(L<=0n){if(f<0)nonpositive++;continue}let w=root(L);if(C(w)===L){if(f>=0)throw Error("false sieve rejection");triangles.push({roots:[i,a,b].map(q=>vertices[q].a+"/"+vertices[q].b),closure:w+"/"+den})}}
 if(local)mixedCenters++}
 if(existing>triangles.length)throw Error("missed existing");
 return {A:ar.length,B:bl.length,BOld:bOld.size,rank2Seeds:seeds.size,seed27,sourceEdges,sourceQuartets,vertices:vertices.length,edges:edges.size,edgeAudits,totalWedges,novel,reject,exact,nonpositive,samples,existing,mixedCenters,commonCenters,maxDegree,counts,primes,perPrime,triangles,Brepresentations:bl.map(p=>p.map(String))};
}
const fs=require('fs'); console.log(JSON.stringify(mixedSearch(JSON.parse(fs.readFileSync(process.argv[2])),JSON.parse(fs.readFileSync(process.argv[3]))[1]),null,2));
