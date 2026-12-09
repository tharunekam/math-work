// Research-only, independent exact replay. Usage: node replay.js affine-grid.json
const fs=require('fs');
function replay(data){
const abs=n=>n<0n?-n:n,mod=(n,m)=>(n%m+m)%m,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},N=z=>z[0]**2n+z[1]**2n,delta=(a,b)=>[a[0]-b[0],a[1]-b[1]],dot=(a,b)=>a[0]*b[0]+a[1]*b[1],det=(a,b)=>a[0]*b[1]-a[1]*b[0],rot=(z,j)=>j===0?z:j===1?[-z[1],z[0]]:j===2?[-z[0],-z[1]]:[z[1],-z[0]],prod=x=>x.reduce((a,b)=>a*b,1n),key=z=>z.join(",");
const assert=(h,m)=>{if(!h)throw Error(m)};
let counts={configs:0,edges:0,localChecks:0,pinnedLabels:0,gridPoints:0,gridEdges:0,gridResidueChecks:0,gridFiberChecks:0,gridNoTripleBounds:0,gridMoves:0,syntheticGroups:0,syntheticTriples:0,syntheticLargeFibers:0,polygonChecks:0},details=[],witness=null;
for(const d of data){
let p=d.ps.map(BigInt),g=d.gs.map(z=>z.map(BigInt)),Q=prod(p),cap=BigInt(d.cap);
const has=(c,t,j)=>c===0?Math.floor((j%4)/2)===(j<4?Math.floor(t/2):t%2):j%2===(j<4?Math.floor(t/2):t%2);
const points=A=>A.map((a,c)=>a.flatMap((T,t)=>T.flatMap(o=>Array.from({length:4},(_,j)=>({z:rot(o.z.map(BigInt),j),t,E:o.E})))));
for(const [A,expected] of [[d.initial,d.baseline],[d.A,d.final]]){
let X=points(A),n=X[0].length,K=new Set(),G=0n,R=0n,pin=X.map(a=>a.map(()=>new Map())),pairs=Array.from({length:4},()=>Array.from({length:4},()=>new Set()));
assert(n===X[1].length&&new Set(X.flat().map(x=>key(x.z))).size===2*n,"card");
for(let c=0;c<2;c++)for(const a of X[c]){
let v=N(a.z);if(v>R)R=v;assert(v>0n&&v<=cap&&4n*v<Q&&mod(a.z[0]+a.z[1],2n)===BigInt(c),"cap parity");
for(let j=0;j<8;j++){let [x,y]=a.z,[u,w]=g[j];let f=mod(u*x+w*y,p[j])===0n&&mod(u*y-w*x,p[j])===0n;let h=mod(u*x-w*y,p[j])===0n&&mod(u*y+w*x,p[j])===0n;assert(f===has(c,a.t,j)&&h===a.E.includes(j),"type");counts.localChecks++}
}
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=X[0][i],b=X[1][j],k=N(a.z)+N(b.z)-2n*dot(a.z,b.z);assert(k>0n,"zero");K.add(k);G=gcd(G,k);pairs[a.t][b.t].add(k);for(let h=0;h<8;h++)if(has(0,a.t,h)&&has(1,b.t,h))assert(k%p[h]===0n,"shared");for(const [c,h] of [[0,i],[1,j]]){let m=pin[c][h];m.set(k,(m.get(k)||0)+1)}counts.edges++}
let deficit=pin.flat().reduce((s,m)=>s+n-m.size,0),fibers=pin.flat().map(m=>Math.max(...m.values()));counts.pinnedLabels+=pin.flat().reduce((s,m)=>s+m.size,0);
assert(K.size===expected.K&&G===BigInt(expected.gcdK)&&R===BigInt(expected.rad)&&deficit===expected.deficit&&Math.max(...fibers)===expected.maxFiber&&JSON.stringify(pairs.map(a=>a.map(s=>s.size)))===JSON.stringify(expected.pair),"metrics");counts.configs++;
}
let X=points(d.A);
for(const s of d.steps){
let P=BigInt(s.P),L=BigInt(s.L),M=BigInt(s.step),m=M/2n,gg=s.g.map(BigInt),S=N(gg),h=BigInt(s.offset);
assert(M===2n*P*L&&gcd(P,L)===1n,"step");let a0=null;for(let j=0n;j<2n*L;j++){let q=2n*P*j;if(mod(q-h,L)===0n){a0=q;break}}
assert(a0!==null,"offset");let b0=a0-h;assert(mod(a0,2n)===0n&&mod(b0,2n)===1n,"offset parity");
let Z=[X[0].filter(a=>a.t===s.t),X[1].filter(a=>a.t===s.s)].map((a,c)=>a.map(o=>{
let x=dot(o.z,gg),y=det(gg,o.z);assert(x%S===0n&&y%S===0n,"quotient");let z=[x/S,y/S],res=z.map(x=>mod(x,M));let phase=[0,1,2,3].filter(j=>key(rot([c?b0:a0,0n],j).map(x=>mod(x,M)))===key(res));
assert(phase.length>=1,"phase");counts.gridPoints++;return {z,phase:phase[0]};
}));
let local=new Set(),maxFiber=0,phaseMax=0,diam2=[0n,0n];
for(let c=0;c<2;c++)for(const x of Z[c])for(const y of Z[c]){let v=N(delta(x.z,y.z));if(v>diam2[c])diam2[c]=v}
for(let c=0;c<2;c++)for(const a of Z[c]){
let F=new Map(),H=new Map();
for(const b of Z[1-c]){
let v=delta(b.z,a.z),k=N(v);F.set(k,(F.get(k)||0)+1);if(c===0)local.add(k);let ky=key([k,b.phase]);H.set(ky,(H.get(ky)||0)+1);assert(gcd(gcd(v[0],v[1]),m)===1n,"primitive offset");counts.gridResidueChecks++;if(c===0)counts.gridEdges++;
}
for(const k of F.values())maxFiber=Math.max(maxFiber,k);
for(const k of H.values()){phaseMax=Math.max(phaseMax,k);assert(BigInt(k)*M*M*m<=2n*M*M*m+2n*diam2[1-c],"area cap");if(diam2[1-c]<M*M*m){assert(k<=2,"triple");counts.gridNoTripleBounds++}counts.gridFiberChecks++}
}
details.push({n:d.final.n,prime:d.ps[3],t:s.t,s:s.s,localK:local.size,before:d.baseline.pair[s.t][s.s],maxFiber,phaseMax,diam2:diam2.map(String),threshold:String(M*M*m)});counts.gridMoves++;
}
}
// Independent synthetic equal-radius cosets (all coordinates enumerated, not constructed from the proof).
for(let M=2n;M<=19n;M++){
let m=M/gcd(M,2n),groups=new Map();
for(let x=-60n;x<=60n;x++)for(let y=-60n;y<=60n;y++){
let z=[x,y],a=mod(x,M),b=mod(y,M);if(gcd(gcd(a,b),m)!==1n)continue;let k=N(z),id=key([a,b,k]);if(!groups.has(id))groups.set(id,[]);groups.get(id).push(z);
}
for(const F of groups.values()){
counts.syntheticGroups++;if(F.length<3)continue;counts.syntheticLargeFibers++;
let D=0n;for(let x of F)for(let y of F){let q=N(delta(x,y));if(q>D)D=q}
assert(BigInt(F.length)*M*M*m<=2n*M*M*m+2n*D,"synthetic polygon bound");counts.polygonChecks++;
for(let i=0;i<F.length;i++)for(let j=i+1;j<F.length;j++)for(let k=j+1;k<F.length;k++){
let T=det(delta(F[j],F[i]),delta(F[k],F[i]));assert(T!==0n&&T%(M*M*m)===0n,"det divisibility");assert(D>=M*M*m,"diameter bound");counts.syntheticTriples++;
if(!witness&&M>=3n)witness={M:String(M),m:String(m),F:F.map(z=>z.map(String)),norm:String(N(F[0])),D:String(D),det:String(T)};
}
}
}
return {counts,details,witness};
}
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
