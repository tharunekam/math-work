function replay(){
const assert=(x,m)=>{if(!x)throw Error(m)},N=2**22,mod=x=>(x%N+N)%N;
let root=0;for(let m=2;m<N;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
const v=x=>{if(!x)throw Error("zero");let k=0;while(x%2===0){x/=2;k++}return k};
let seed=0x5e32da7b;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
const S={configurations:0,normChecks:0,unequalSplitUnitChecks:0,sameSplitUnitChecks:0,distinctSplitTriangleChecks:0,tagCliqueChecks:0,deepBitCodeChecks:0,labels:0,strictImprovementsOverPaletteCode:0,positiveLabelsCertified:0,configsCertified:0,newBeyondPaletteCode:0,commonMod4Cases:0,commonMod8CosetCases:0,commonCosetCasesWithTerminalProof:0,failures:0};
const allowed=(u,j,w)=>j===1?(w===u||w===(5*u)%8):j===2?w===(3*u)%8:w===(7*u)%8;
function clique(A,ok){let best=0;function rec(B,c){if(c>best)best=c;while(B.length&&c+B.length>best){let x=B[0];B=B.slice(1);rec(B.filter(y=>ok(x,y)),c+1)}}rec(A,0);return best}
function run(A){
const n=A.length,R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]),E=Array.from({length:n},()=>Array(n)),L=new Map,G=new Map;
let amin=Infinity,bmin=Infinity,K=0;
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=A[i][0]-A[j][0],b=A[i][1]-A[j][1],d=a*a+a*b+2*b*b,dx=mod(R[j][0]-R[i][0]),dy=mod(R[j][1]-R[i][1]),l=v(dx),r=v(dy);assert(l+r===v(d),"norm");amin=Math.min(amin,l);bmin=Math.min(bmin,r);K=Math.max(K,l+r);E[i][j]={d,l,r,dx};E[j][i]={d,l,r,dx:mod(-dx)};S.normChecks++}
K-=amin+bmin;let unit=0;
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const e=E[i][j],k=e.l+e.r-amin-bmin,u=e.d/2**(e.l+e.r)%8;for(const f of [e,E[j][i]]){f.k=k;f.u=u;f.a=e.l-amin;f.tag=8*f.a+f.dx/2**f.l%8}if(!L.has(e.d))L.set(e.d,{k,u,s:new Set,tags:new Set,m:0,stars:new Map});const z=L.get(e.d);z.s.add(e.a);z.m++;for(const [x,y] of [[i,j],[j,i]]){z.tags.add(E[x][y].tag);if(!z.stars.has(x))z.stars.set(x,[]);z.stars.get(x).push(y)}if(!G.has(k))G.set(k,new Set);G.get(k).add(u);if(k===0)unit=Math.max(unit,e.d)}
assert(unit>0&&L.get(unit).m<=n,"unit");
const U=[...new Set([...L.values()].map(z=>z.u))],coset=[new Set([1]),new Set([1,3]),new Set([1,5])].some(H=>U.every(u=>H.has(u*U[0]%8)));
if(U.every(u=>u%4===U[0]%4))S.commonMod4Cases++;if(coset)S.commonMod8CosetCases++;
let cert=false,oldCert=false,terminalCert=false;
for(const [d,z] of L){
 const {k,u,s,m,tags}=z,J=[];for(let j=1;k+2*j<=K;j++)if([...(G.get(k+2*j)||[])].some(w=>allowed(u,j,w)))J.push(j);
 const old=clique([...s],(a,b)=>G.has(k-Math.abs(a-b)))*2**J.length;
 const deep=J.filter(j=>j>=3),ok=(ta,tb)=>{const a=Math.floor(ta/8),b=Math.floor(tb/8),x=ta%8,y=tb%8;const grade=a!==b?k-Math.abs(a-b):k+2*v(Math.abs(x-y));return (G.get(grade)||new Set).has((8-u*x*y%8)%8)};
 const C=clique([...tags],ok),bound=C*2**deep.length;assert(2*m<=n*bound,"tag degree bound");S.labels++;
 if(bound<old)S.strictImprovementsOverPaletteCode++;
 if(k>0&&old<=2)oldCert=true;
 if(k>0&&bound<=2){assert(m<=n,"rare");S.positiveLabelsCertified++;cert=true;if(k===K)terminalCert=true}
 for(const [i,ns] of z.stars){const groups=new Map;for(const j of ns){const tag=E[i][j].tag;if(!groups.has(tag))groups.set(tag,[]);groups.get(tag).push(j)}const T=[...groups.keys()];assert(T.length<=C,"tag clique");S.tagCliqueChecks++;
  for(const [tag,pts] of groups){let codes=new Set;for(const x of pts){const f=E[i][x],w=f.dx/2**f.l;assert(f.l+Math.max(0,...deep)<22,"precision");const code=deep.map(j=>Math.floor(w/2**j)%2).join("");assert(!codes.has(code),"deep bit code");codes.add(code);S.deepBitCodeChecks++}assert(pts.length<=2**deep.length,"deep count")}
  for(let h=0;h<ns.length;h++)for(let t=h+1;t<ns.length;t++){const x=ns[h],y=ns[t],f=E[i][x],g=E[i][y],ch=E[x][y];assert(ch.u===(8-u*(f.tag%8)*(g.tag%8)%8)%8,"chord unit");if(f.a===g.a)S.sameSplitUnitChecks++;else S.unequalSplitUnitChecks++;if(f.tag!==g.tag)assert(ok(f.tag,g.tag),"tag adjacency")}
  for(let h=0;h<ns.length;h++)for(let t=h+1;t<ns.length;t++)for(let w=t+1;w<ns.length;w++){const x=ns[h],y=ns[t],z=ns[w],splits=new Set([E[i][x].a,E[i][y].a,E[i][z].a]);if(splits.size!==3)continue;assert(E[x][y].u*E[y][z].u*E[x][z].u%8===(8-u)%8,"triple product");S.distinctSplitTriangleChecks++}
 }
}
if(cert){assert([...L.values()].filter(z=>z.m<=n).length>=2,"two rare");S.configsCertified++;if(!oldCert)S.newBeyondPaletteCode++}
if(coset){assert(K>0&&terminalCert,"coset terminal");S.commonCosetCasesWithTerminalProof++}
S.configurations++;
}
const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
for(let t=0;t<10000;t++){const n=5+rand(24),A=[],seen=new Set;while(A.length<n){let a=rand(37)-18,b=rand(37)-18;if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}run(A)}
// A separate structured sample of collinear points is not included in the main metrics.
return S;
}
console.log(JSON.stringify(replay(),null,2));
