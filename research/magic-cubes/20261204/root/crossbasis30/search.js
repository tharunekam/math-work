function search4(B=2){
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},C=x=>x*x*x,norm=p=>{let g=p.reduce(gcd,0n);if(!g)throw Error("zero");if(p[2]<0n||(!p[2]&&p[0]<0n))g=-g;return p.map(x=>x/g)},O=[1n,-1n,0n],neg=p=>[p[1],p[0],p[2]],eq=(p,q)=>p.every((x,i)=>x===q[i]),D=152551n;
function add(p,q){if(!p[2])return q;if(!q[2])return p;if(eq(p,q)){let [a,b,c]=p;return norm(neg([a*(C(a)+2n*C(b)),-b*(2n*C(a)+C(b)),c*(C(a)-C(b))]))}let u=0n,v=0n;for(let i=0;i<3;i++){let k=i===2?-D:1n;u+=k*p[i]*p[i]*q[i];v+=k*p[i]*q[i]*q[i]}return norm(neg(p.map((x,i)=>-v*x+u*q[i])))}
function mult(p){let a=[O,p];for(let n=2;n<=3;n++)a.push(add(a[n-1],p));return n=>n<0?neg(a[-n]):a[n]}
const rat=(a,b=1n)=>{if(!b)throw Error("zero denom");let g=gcd(a,b);if(b<0n)g=-g;return [a/g,b/g]}, plus=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),minus=(a,b)=>rat(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),times=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),same=(a,b)=>a[0]===b[0]&&a[1]===b[1],scale=(a,k)=>rat(k*a[0],a[1]);
function toW(p){let [a,b,c]=p;if(!c)return null;return [rat(12n*D*c,a+b),rat(36n*D*(a-b),a+b)]}
function wneg(p){return p?[p[0],scale(p[1],-1n)]:null}
function wadd(p,q){if(!p)return q;if(!q)return p;let [x,y]=p,[u,v]=q;if(same(x,u)&&plus(y,v)[0]===0n)return null;let s=same(x,u)?div(scale(times(x,x),3n),scale(y,2n)):div(minus(v,y),minus(u,x));let X=minus(minus(times(s,s),x),u),Y=minus(times(s,minus(x,X)),y);return [X,Y]}
function wmult(p){let a=[null,p];for(let n=2;n<=3;n++)a.push(wadd(a[n-1],p));return n=>n<0?wneg(a[-n]):a[n]}
function root(x){if(x<0n)throw Error("negative root");if(!x)return 0n;let a=1n<<BigInt(Math.ceil(x.toString(2).length/3));for(;;){let b=(2n*a+x/(a*a))/3n;if(b>=a){if(C(a)>x||C(a+1n)<=x)throw Error("bracket");return a}a=b}}
const seeds=[[54n,-17n,1n],[55n,-24n,1n],[226n,-225n,1n],[705n,-668n,7n]],S=[178n,-115n,3n];if(!eq(add(seeds[1],neg(seeds[2])),S))throw Error("alternate basis relation");
const M=seeds.map(mult),W=seeds.map(p=>wmult(toW(p))),reps=new Map();let points=0,positive=0,fourPositive=0,wAudits=0,maxBits=0;
function record(p,mask,v){if(C(p[0])+C(p[1])!==D*C(p[2]))throw Error("curve");if(!p[2]||p[0]*p[1]>=0n)return;let u=p[0]>0n?p[0]:p[1],w=p[0]>0n?-p[1]:-p[0],z=p[2],key=[u,w,z].join(",");maxBits=Math.max(maxBits,u.toString(2).length,w.toString(2).length,z.toString(2).length);if(reps.has(key)){reps.get(key).mask|=mask;return}reps.set(key,{u,w,z,mask,v})}
for(let n=0;n<=B;n++)for(let k=-B;k<=B;k++)for(let l=-B;l<=B;l++)for(let m=-B;m<=B;m++){let v=[n,k,l,m],first=v.find(x=>x!==0);if(!first||first<0)continue;points++;let p=v.reduce((q,x,i)=>add(q,M[i](x)),O),q=v.reduce((q,x,i)=>wadd(q,W[i](x)),null),z=toW(p);if(q===null?z!==null:!z||!same(q[0],z[0])||!same(q[1],z[1]))throw Error("Weierstrass disagreement");wAudits++;if(p[2]&&p[0]*p[1]<0n){positive++;if(v.every(x=>x!==0))fourPositive++}record(p,1,v)}
const basisCounts=[];
for(const [flag,ss] of [[2,seeds.slice(0,3)],[4,[seeds[0],S,seeds[1]]]]){
 const mm=ss.map(mult),ww=ss.map(p=>wmult(toW(p)));let total=0,pos=0,old=reps.size;
 for(let n=0;n<=3;n++)for(let k=-3;k<=3;k++)for(let l=-3;l<=3;l++){
 let v=[n,k,l],first=v.find(x=>x!==0);if(!first||first<0)continue;
 let p=v.reduce((q,x,i)=>add(q,mm[i](x)),O),q=v.reduce((q,x,i)=>wadd(q,ww[i](x)),null),z=toW(p);
 if(q===null?z!==null:!z||!same(q[0],z[0])||!same(q[1],z[1]))throw Error("basis audit");
 total++;wAudits++;if(p[2]&&p[0]*p[1]<0n)pos++;record(p,flag,v);
 }
 basisCounts.push({flag,total,pos,newRepresentations:reps.size-old});
}
const extra=[[226,225,1],[55,24,1],[54,17,1],[178,115,3],[705,668,7],[28381,28362,67],[4297,2313,76],[60874,60285,349],[35111,2792,657],[35829,4829,670],[54699,46699,740]];
let before=reps.size;for(let [a,b,c] of extra)record([BigInt(a),-BigInt(b),BigInt(c)],8,null);let addedLow=reps.size-before;
const primes=[7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151],mod=(a,p)=>(a%p+p)%p,res=(a,p)=>Number((a%BigInt(p)+BigInt(p))%BigInt(p)),cubic=primes.map(p=>new Set(Array.from({length:p},(_,x)=>x*x*x%p)));
let verts=[],ids=new Map(),adj=[],edges=new Map(),quartets=0,newQuartets=0,attempts=0;
function vertex(a,b){let g=gcd(a,b);a/=g;b/=g;let key=a+"/"+b;if(ids.has(key))return ids.get(key);let i=verts.length;ids.set(key,i);verts.push({a,b,ar:primes.map(p=>res(C(a%BigInt(p)),p)),br:primes.map(p=>res(C(b%BigInt(p)),p))});adj.push(new Map());return i}
function edge(a,b,c,d,mask){let i=vertex(a,b),j=vertex(c,b);if(i===j)throw Error("loop");attempts++;let key=i<j?i+","+j:j+","+i,old=edges.get(key);if(old){old.mask|=mask;return}let u=verts[i],v=verts[j],den=u.b*v.b,L=C(u.a*v.b)+C(v.a*u.b)-C(den);if(L<=0n||L*C(b)!==C(d)*C(den))throw Error("edge audit");let obj={mask};edges.set(key,obj);adj[i].set(j,obj);adj[j].set(i,obj)}
let rr=[...reps.values()];for(let i=0;i<rr.length;i++)for(let j=i+1;j<rr.length;j++){let U=rr[i],V=rr[j],w=U.u*V.z,z=V.w*U.z,x=U.w*V.z,y=V.u*U.z,g=[w,x,y,z].reduce(gcd,0n);[w,x,y,z]=[w/g,x/g,y/g,z/g];if(new Set([w,x,y,z].map(String)).size!==4)continue;if(C(w)+C(z)!==C(x)+C(y))throw Error("quartet");quartets++;let mask=(U.mask&V.mask)&7;if(!mask){newQuartets++;mask=8;}edge(x,w,y,z,mask);edge(x,z,y,w,mask);edge(w,x,z,y,mask);edge(w,y,z,x,mask)}
let wedges=0,rank4Wedges=0,modRejected=0,exactTests=0,nonpositive=0,existing=0,maxDegree=0,triangles=[],auditSamples=0;
for(let i=0;i<adj.length;i++){let nb=[...adj[i]];maxDegree=Math.max(maxDegree,nb.length);for(let j=0;j<nb.length;j++)for(let k=j+1;k<nb.length;k++){wedges++;let [a,e]=nb[j],[b,f]=nb[k],u=verts[a],v=verts[b];if(!((e.mask&f.mask)&7))rank4Wedges++;else continue;if(adj[a].has(b))existing++;let fail=false;for(let l=0;l<primes.length;l++){let p=primes[l],r=mod(u.ar[l]*v.br[l]+v.ar[l]*u.br[l]-u.br[l]*v.br[l],p);if(!cubic[l].has(r)){fail=true;break}}if(fail){modRejected++;if(rank4Wedges%997!==0)continue;auditSamples++}else exactTests++;let den=u.b*v.b,L=C(u.a*v.b)+C(v.a*u.b)-C(den);if(L<=0n){if(!fail)nonpositive++;continue}let w=root(L);if(C(w)===L){if(fail)throw Error("false sieve rejection");triangles.push({roots:[i,a,b].map(q=>verts[q].a+"/"+verts[q].b),thirdEdge:rat(w,den).map(String).join("/")})}}}
if(existing>triangles.length)throw Error("existing triangle missed");let rank4Edges=[...edges.values()].filter(e=>e.mask&8).length;
return {B,basisCounts,D:String(D),seeds:seeds.map(p=>p.map(String)),points,wAudits,positive,fourPositive,addedLow,reps:rr.length,maxBits,quartets,newQuartets,attempts,vertices:verts.length,edges:edges.size,rank4Edges,wedges,rank4Wedges,modRejected,exactTests,nonpositive,auditSamples,existing,maxDegree,triangles,representations:rr.map(r=>({u:String(r.u),v:String(r.w),c:String(r.z),mask:r.mask,coefficients:r.v}))};
}


console.log(JSON.stringify(search4(),null,2));
