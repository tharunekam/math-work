function leafSearch(A,B,N=4,K=8){
 const C=x=>x*x*x,abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},norm=p=>{let g=p.reduce(gcd,0n);if(!g)throw Error("zero");if(p[2]<0n)g=-g;return p.map(x=>x/g)},O=[1n,-1n,0n],neg=p=>[p[1],p[0],p[2]],eq=(p,q)=>p.every((x,i)=>x===q[i]);
 function add(p,q,D){if(!p[2])return q;if(!q[2])return p;if(eq(p,q)){let [a,b,c]=p;return norm(neg([a*(C(a)+2n*C(b)),-b*(2n*C(a)+C(b)),c*(C(a)-C(b))]))}let u=0n,v=0n;for(let i=0;i<3;i++){let k=i===2?-D:1n;u+=k*p[i]*p[i]*q[i];v+=k*p[i]*q[i]*q[i]}return norm(neg(p.map((x,i)=>-v*x+u*q[i])))}
 function mult(p,D){let a=[O,p];for(let n=2;n<=N;n++)a.push(add(a[n-1],p,D));return n=>n<0?neg(a[-n]):a[n]}
 function root(n){if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/3));for(;;){let y=(2n*x+n/(x*x))/3n;if(y>=x)return x;x=y}}
 const primes=[7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211],tabs=primes.map(p=>{let t=new Uint8Array(p);for(let x=0;x<p;x++)t[x*x*x%p]=1;return t}),mod=(x,p)=>((x%p)+p)%p,res=(x,p)=>Number(mod(x,BigInt(p)));
 const seeds=new Map(),V=new Map(),adj=new Map(),edges=new Set(),old=new Set();
 function rat(a,b){let g=gcd(a,b);return [a/g,b/g]}
 function vertex(a,b){let [n,d]=rat(a,b),k=n+"/"+d;if(!V.has(k)){V.set(k,{n,d,nr:primes.map(p=>res(C(n%BigInt(p)),p)),dr:primes.map(p=>res(C(d%BigInt(p)),p))});adj.set(k,new Set())}return k}
 function edge(a,b,y,z,c,isOld){if(a<=0n||b<=0n||y<=0n||z<=0n||c<=0n)return;if(C(y)-C(z)!==(C(b)-C(a))*C(c))throw Error("edge identity");if(new Set([b*c,a*c,y,z].map(String)).size!==4)return;let i=vertex(a,b),j=vertex(y,b*c),key=i<j?i+"|"+j:j+"|"+i;if(isOld)old.add(key);if(!edges.has(key)){edges.add(key);adj.get(i).add(j);adj.get(j).add(i)}}
 function seed(W,X,Y,Z){if(new Set([W,X,Y,Z].map(String)).size!==4)return;let g=gcd(W,X),a=X/g,b=W/g,Q=norm([Y,-Z,g]),D=C(b)-C(a);if(C(Q[0])+C(Q[1])!==D*C(Q[2]))throw Error("seed");edge(a,b,Y,Z,g,true);let k=a+"/"+b;if(!seeds.has(k))seeds.set(k,{a,b,D,qs:new Map()});seeds.get(k).qs.set(Q.join(","),Q)}
 function choose(rs){return rs.map(r=>r.map(BigInt)).sort((x,y)=>x[0]<y[0]?-1:x[0]>y[0]?1:0).slice(0,K)}
 const inputs=[choose(A),choose(B)];
 for(let rs of inputs)for(let i=0;i<rs.length;i++)for(let j=i+1;j<rs.length;j++){let [u,v,c]=rs[i],[s,t,d]=rs[j],w=u*d,x=v*d,y=s*c,z=t*c;if(C(w)-C(x)!==C(y)-C(z))throw Error("quartet");seed(w,y,x,z);seed(y,w,z,x);seed(z,x,y,w);seed(x,z,w,y)}
 // Certify independence via finite-field doubling images, using a different model.
 function cert(P,Q,D){let target=432n*D*D;if(C(root(target))===target)return null;let found=[0,0,0];for(let p of primes){if(!res(6n*D,p))continue;let m=x=>((x%p)+p)%p,inv=x=>{let y=1;for(let i=0;i<p-2;i++)y=m(y*x);return y},key=q=>q===null?"O":q.join(","),slope=(a,b)=>m(a*inv(m(b)));
 function plus(a,b){if(a===null)return b;if(b===null)return a;let [x,y]=a,[u,v]=b;if(x===u&&m(y+v)===0)return null;let l=x===u?slope(3*x*x,2*y):slope(v-y,u-x);let z=m(l*l-x-u);return [z,m(l*(x-z)-y)]}
 function map(q){let [a,b,c]=q.map(x=>res(x,p)),d=m(a+b);if(!d)return null;return [m(res(12n*D,p)*c*inv(d)),m(res(36n*D,p)*m(a-b)*inv(d))]}
 let sq=new Map();for(let y=0;y<p;y++){let k=m(y*y);if(!sq.has(k))sq.set(k,[]);sq.get(k).push(y)}let doubles=new Set(["O"]),B0=res(-432n*D*D,p);
 for(let x=0;x<p;x++)for(let y of sq.get(m(x*x*x+B0))??[])doubles.add(key(plus([x,y],[x,y])));
 let a=map(P),b=map(Q);for(let [i,r] of [a,b,plus(a,b)].entries())if(!found[i]&&!doubles.has(key(r)))found[i]=p;if(found.every(Boolean))return found}return null}
 let points=0,positive=0,rank2=[],uncertified=0,maxBits=0;
 for(let [k,{a,b,D,qs}] of seeds){let P=[b,-a,1n],mp=mult(P,D);for(let Q of qs.values()){let receipt=cert(P,Q,D);if(receipt)rank2.push({center:k,D:String(D),Q:Q.map(String),primes:receipt});else uncertified++;let mq=mult(Q,D);for(let i=0;i<=N;i++)for(let j=-N;j<=N;j++){if(!i&&j<=0)continue;let p=add(mp(i),mq(j),D);if(C(p[0])+C(p[1])!==D*C(p[2]))throw Error("point");points++;maxBits=Math.max(maxBits,...p.map(x=>abs(x).toString(2).length));if(!p[2]||p[0]*p[1]>=0n)continue;let [y,z]=p[0]>0n?[p[0],-p[1]]:[p[1],-p[0]];positive++;edge(a,b,y,z,p[2],false)}}}
 let wedges=0,oldWedges=0,reject=0,exact=0,negative=0,sampled=0,triangles=[],perPrime=primes.map(()=>0);let ek=(i,j)=>i<j?i+"|"+j:j+"|"+i;
 for(let [center,ns] of adj){let list=[...ns];for(let i=0;i<list.length;i++)for(let j=i+1;j<list.length;j++){let a=list[i],b=list[j];if(old.has(ek(center,a))&&old.has(ek(center,b))){oldWedges++;continue}wedges++;let u=V.get(a),v=V.get(b),bad=-1;for(let l=0;l<primes.length;l++){let p=primes[l],r=((u.nr[l]*v.dr[l]+v.nr[l]*u.dr[l]-u.dr[l]*v.dr[l])%p+p)%p;if(!tabs[l][r]){bad=l;break}}if(bad>=0){reject++;perPrime[bad]++;if(wedges%53!==0)continue;sampled++}else exact++;
 let den=u.d*v.d,L=C(u.n*v.d)+C(v.n*u.d)-C(den);if(L<=0n){if(bad<0)negative++;continue}let z=root(L);if(C(z)===L){if(bad>=0)throw Error("bad sieve");triangles.push({center,a,b,closure:z+"/"+den})}}}
 return {N,K,inputs:inputs.map(rs=>rs.map(r=>r.map(String))),seeds:seeds.size,seedPairs:rank2.length+uncertified,rank2,uncertified,points,positive,maxBits,vertices:V.size,edges:edges.size,oldEdges:old.size,newEdges:edges.size-old.size,wedges,oldWedges,reject,exact,negative,sampled,primes,perPrime,triangles}
}
const fs=require('fs');const A=JSON.parse(fs.readFileSync(process.argv[2])).representations.map(x=>[x.u,x.v,x.c]);const B=JSON.parse(fs.readFileSync(process.argv[3])).Brepresentations;console.log(JSON.stringify(leafSearch(A,B),null,2));
