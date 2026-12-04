function search(H=240,N=3){
 const abs=a=>a<0n?-a:a,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},cube=x=>x*x*x;
 const norm=p=>{let g=p.reduce(gcd,0n);if(!g)throw Error("zero projective point");if(p[2]<0n||(!p[2]&&p[0]<0n))g=-g;return p.map(x=>x/g)}, neg=p=>[p[1],p[0],p[2]], eq=(p,q)=>p.every((x,i)=>x===q[i]),O=[1n,-1n,0n];
 function add(p,q,D){if(!p[2])return q;if(!q[2])return p;if(eq(p,q)){let [a,b,c]=p;return norm(neg([a*(cube(a)+2n*cube(b)),-b*(2n*cube(a)+cube(b)),c*(cube(a)-cube(b))]))}let u=0n,v=0n;for(let i=0;i<3;i++){let k=i===2?-D:1n;u+=k*p[i]*p[i]*q[i];v+=k*p[i]*q[i]*q[i]}return norm(neg(p.map((x,i)=>-v*x+u*q[i])))}
 function mul(p,D){let a=[O,p];for(let n=2;n<=N;n++)a.push(add(a[n-1],p,D));return a}
 function root(x){if(x<0n)throw Error("negative");if(!x)return 0n;let a=1n<<BigInt(Math.ceil(x.toString(2).length/3));for(;;){let b=(2n*a+x/(a*a))/3n;if(b>=a){if(cube(a)>x||cube(a+1n)<=x)throw Error("cube bracket");return a}a=b}}
 const primes=[];for(let p=7;p<=199;p++)if(p%3===1&&Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(i=>p%i))primes.push(p);
 const m=(a,p)=>(a%p+p)%p, res=(a,p)=>Number((a%BigInt(p)+BigInt(p))%BigInt(p));
 const squares=primes.map(p=>new Set(Array.from({length:p},(_,x)=>x*x%p))), cubic=primes.map(p=>new Set(Array.from({length:p},(_,x)=>x*x*x%p)));
 function independence(D,a,b,c,d){
   // Odd rational torsion follows from absence of rational 2-torsion.
   let z=432n*D*D;if(cube(root(z))===z)return null;
   let s1=0n,s2=0n,rows=[];
   for(let i=0;i<primes.length;i++){let p=primes[i];if(D%BigInt(p)===0n)continue;let k=res(z,p),es=[];for(let e=0;e<p;e++)if(e*e*e%p===k)es.push(e);if(es.length!==3)continue;
     let xx=(u,v)=>res(12n*(u*u+u*v+v*v),p);
     let signature=x=>es.reduce((t,e,j)=>{let f=m(x-e,p);if(!f)f=m(es.filter(q=>q!==e).reduce((r,q)=>m(r*(e-q),p),1),p);if(!f)throw Error("bad root");return t|(!squares[i].has(f)?1<<j:0)},0);
     let u=signature(xx(a,b)),v=signature(xx(c,d));s1=(s1<<3n)|BigInt(u);s2=(s2<<3n)|BigInt(v);rows.push({p,roots:es,P:u,Q:v});
     if(s1&&s2&&s1!==s2)return rows;
   }return null;
 }
 // Independent doubling enumeration verifies the recorded Kummer masks on every certificate.
 let doublingAudits=0;const doubleCache=new Map();
 function audit(D,a,b,c,d,rows){
   let t1="",t2="";
   for(let {p,roots,P,Q} of rows){let k=res(432n*D*D,p),key=p+":"+k,tab=doubleCache.get(key);
     if(!tab){let inv=x=>{for(let y=1;y<p;y++)if(m(x*y,p)===1)return y;throw Error("inverse")};let pts=[];for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(m(y*y-x*x*x+k,p)===0)pts.push([x,y]);let ds=new Set(["O"]);for(let [x,y] of pts){if(!y)continue;let l=m(3*x*x*inv(2*y),p),u=m(l*l-2*x,p),v=m(l*(x-u)-y,p);ds.add(u+","+v)};if((pts.length+1)!==4*ds.size)throw Error("doubling index");tab={ds,inv};doubleCache.set(key,tab)}
     let pt=(u,v)=>{let S=u*u+u*v+v*v;return [res(12n*S,p),res(36n*S*(u+v),p)]};
     let A=pt(a,b),B=pt(c,d);for(let [x,y] of [A,B])if(m(y*y-x*x*x+k,p))throw Error("Weierstrass seed");let sum;if(A[0]===B[0]&&m(A[1]+B[1],p)===0)sum="O";else{let l=A[0]===B[0]?m(3*A[0]*A[0]*tab.inv(2*A[1]),p):m((B[1]-A[1])*tab.inv(B[0]-A[0]),p),x=m(l*l-A[0]-B[0],p),y=m(l*(A[0]-x)-A[1],p);sum=x+","+y}
     if(tab.ds.has(A.join(","))!==(P===0)||tab.ds.has(B.join(","))!==(Q===0)||tab.ds.has(sum)!==(P===Q))throw Error("Kummer/doubling disagreement");doublingAudits++;t1+=P;t2+=Q;
   }
   if(!/[1-7]/.test(t1)||!/[1-7]/.test(t2)||t1===t2)throw Error("not independent");
 }
 let all=new Map(),pairCount=0;for(let a=2;a<=H;a++)for(let b=1;b<a;b++){let D=a*a*a-b*b*b;if(!all.has(D))all.set(D,[]);all.get(D).push([a,b]);pairCount++}
 let seeds=[],marked=new Set(),collisionFibers=0;for(let [D,ps] of all){if(ps.length<2)continue;collisionFibers++;for(let i=0;i<ps.length;i++)for(let j=i+1;j<ps.length;j++){let z=[...ps[i],...ps[j]].map(BigInt),g=z.reduce(gcd,0n);z=z.map(x=>x/g);let key=z.join(",");if(marked.has(key))continue;marked.add(key);seeds.push(z)}} 
 let vertexMap=new Map(),verts=[],adj=[],edgeSet=new Map(),edgeAttempts=0,quartets=0,mixedQuartets=0,points=0,mixedPoints=0,finitePositive=0,duplicateReps=0,independent=0,independentMixed=0,maxBits=0,certificates=[],seedSummary=[];
 const pv=primes.slice(0,9),cv=cubic.slice(0,9);
 function vertex(a,b){let g=gcd(a,b);a/=g;b/=g;let key=a+"/"+b;if(vertexMap.has(key))return vertexMap.get(key);let id=verts.length;vertexMap.set(key,id);verts.push({a,b,ar:pv.map(p=>res(cube(a%BigInt(p)),p)),br:pv.map(p=>res(cube(b%BigInt(p)),p))});adj.push(new Set());return id}
 function edge(a,b,c,d,mix){let i=vertex(a,b),j=vertex(c,b);if(i===j)throw Error("loop");edgeAttempts++;let key=i<j?i+","+j:j+","+i;if(edgeSet.has(key)){if(mix)edgeSet.get(key).mixed=true;return}adj[i].add(j);adj[j].add(i);edgeSet.set(key,{z:d,den:b,mixed:mix})}
 for(let seed of seeds){let [a,b,c,d]=seed,D=cube(a)-cube(b);if(D!==cube(c)-cube(d))throw Error("seed difference");let rows=independence(D,a,b,c,d);if(rows){audit(D,a,b,c,d,rows);independent++;certificates.push({seed:seed.map(String),D:String(D),rows})}
   let P=mul([a,-b,1n],D),Q=mul([c,-d,1n],D),reps=new Map(),mixedHere=0;
   for(let n=0;n<=N;n++)for(let k=-N;k<=N;k++){if(n===0&&k<=0)continue;let p=add(P[n],k<0?neg(Q[-k]):Q[k],D);points++;let mixed=n>0&&k!==0;if(mixed)mixedPoints++;if(cube(p[0])+cube(p[1])!==D*cube(p[2]))throw Error("plane equation");if(!p[2]||p[0]*p[1]>=0n)continue;finitePositive++;let u=p[0]>0n?p[0]:p[1],v=p[0]>0n?-p[1]:-p[0],w=p[2],key=[u,v,w].join(",");if(reps.has(key)){duplicateReps++;reps.get(key).mixed ||=mixed;continue}if(mixed)mixedHere++;reps.set(key,{u,v,w,mixed,n,k});maxBits=Math.max(maxBits,u.toString(2).length,v.toString(2).length,w.toString(2).length)}
   if(rows)independentMixed+=mixedHere;let rr=[...reps.values()];seedSummary.push({seed:seed.map(String),D:String(D),independent:!!rows,representations:rr.length,mixed:mixedHere});
   for(let i=0;i<rr.length;i++)for(let j=i+1;j<rr.length;j++){let U=rr[i],V=rr[j],w=U.u*V.w,z=V.v*U.w,x=U.v*V.w,y=V.u*U.w,g=[w,x,y,z].reduce(gcd,0n);[w,x,y,z]=[w/g,x/g,y/g,z/g];if(new Set([w,x,y,z].map(String)).size!==4)continue;if(cube(w)+cube(z)!==cube(x)+cube(y))throw Error("quartet equation");quartets++;let mix=U.mixed||V.mixed;if(mix)mixedQuartets++;edge(x,w,y,z,mix);edge(x,z,y,w,mix);edge(w,x,z,y,mix);edge(w,y,z,x,mix)}
 }
 let edgeAudit=0,mixedEdges=0;for(let [key,E] of edgeSet){let [i,j]=key.split(",").map(Number),u=verts[i],v=verts[j],den=u.b*v.b,L=cube(u.a*v.b)+cube(v.a*u.b)-cube(den);if(L*cube(E.den)!==cube(E.z)*cube(den))throw Error("edge audit");edgeAudit++;if(E.mixed)mixedEdges++}
 let wedges=0,modRejected=0,exactTests=0,nonpositive=0,triangles=[],maxDegree=0,existing=0;
 for(let i=0;i<adj.length;i++){let nb=[...adj[i]];maxDegree=Math.max(maxDegree,nb.length);for(let j=0;j<nb.length;j++)for(let k=j+1;k<nb.length;k++){wedges++;let u=verts[nb[j]],v=verts[nb[k]];if(adj[nb[j]].has(nb[k]))existing++;let fail=false;for(let l=0;l<pv.length;l++){let p=pv[l],r=m(u.ar[l]*v.br[l]+v.ar[l]*u.br[l]-u.br[l]*v.br[l],p);if(!cv[l].has(r)){modRejected++;fail=true;break}}if(fail)continue;exactTests++;let den=u.b*v.b,L=cube(u.a*v.b)+cube(v.a*u.b)-cube(den);if(L<=0n){nonpositive++;continue}let w=root(L);if(cube(w)===L)triangles.push({roots:[i,nb[j],nb[k]].map(q=>verts[q].a+"/"+verts[q].b),thirdEdge:w+"/"+den})}}
 if(existing>triangles.length)throw Error("existing edges missed");
 return {H,N,pairCount,collisionFibers,seeds:seeds.length,independent,independentMixed,doublingAudits,points,mixedPoints,finitePositive,duplicateReps,maxBits,quartets,mixedQuartets,edgeAttempts,vertices:verts.length,edges:edgeSet.size,mixedEdges,edgeAudit,maxDegree,wedges,modRejected,exactTests,nonpositive,existing,triangles,certificates,seedSummary};
}
console.log(JSON.stringify(search(),null,2));
