// Research-only independent exact replay. Usage: node replay-triples.js distributed-triples.json
const fs=require('fs');
function replay(d){
const mod=(a,b)=>(a%b+b)%b,abs=a=>a<0n?-a:a,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},N=z=>z[0]*z[0]+z[1]*z[1],dot=(a,b)=>a[0]*b[0]+a[1]*b[1],det=(a,b)=>a[0]*b[1]-a[1]*b[0],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],rot=(z,j)=>j===0?z:j===1?[-z[1],z[0]]:j===2?[-z[0],-z[1]]:[z[1],-z[0]],key=z=>z.join(",");
const assert=(h,m)=>{if(!h)throw Error(m)};
let p=d.ps.map(BigInt),gs=d.gs.map(z=>z.map(BigInt)),M=BigInt(d.M),P=BigInt(d.P),L=BigInt(d.L),g=d.g.map(BigInt),S=N(g),Q=p.reduce((a,b)=>a*b,1n),counts={primes:0,trialDivisors:0,configs:0,edges:0,pointTypeChecks:0,sharedChecks:0,patterns:0,designatedPins:0,witnessEdges:0,triangleChecks:0,parityTriples:0,parityPolygonChecks:0};
for(let i=0;i<p.length;i++){assert(N(gs[i])===p[i],"prime norm");for(let q=2n;q*q<=p[i];q++){assert(p[i]%q!==0n,"prime");counts.trialDivisors++}counts.primes++}
assert(M===2n*P*L&&S===BigInt(d.S)&&Q===BigInt(d.Q),"params");
const has=(c,t,j)=>c===0?Math.floor((j%4)/2)===(j<4?Math.floor(t/2):t%2):j%2===(j<4?Math.floor(t/2):t%2);
const expand=A=>A.map(c=>c.flatMap((T,t)=>T.flatMap(o=>Array.from({length:4},(_,j)=>({z:rot(o.z.map(BigInt),j),t,E:o.E})))));
for(let x of d.results){
for(let {A,stats,W,pat} of [{A:x.baseline,stats:x.baseStats,W:[]},...x.modeResults]){
let X=expand(A),n=X[0].length,sets=X.map(a=>new Set(a.map(o=>key(o.z)))),K=new Set(),pins=X.map(c=>c.map(()=>new Map())),pairs=Array.from({length:4},()=>Array.from({length:4},()=>new Set())),G=0n,R=0n;
assert(X[1].length===n&&new Set([...sets[0],...sets[1]]).size===2*n,"card");
for(let c=0;c<2;c++)for(let a of X[c]){
let v=N(a.z);if(v>R)R=v;assert(v>0n&&4n*v<Q&&mod(a.z[0]+a.z[1],2n)===BigInt(c),"radius parity");
for(let j=0;j<p.length;j++){
let [u,w]=gs[j],[a0,a1]=a.z;
let f=mod(u*a0+w*a1,p[j])===0n&&mod(u*a1-w*a0,p[j])===0n,h=mod(u*a0-w*a1,p[j])===0n&&mod(u*a1+w*a0,p[j])===0n;
assert(f===has(c,a.t,j)&&h===a.E.includes(j),"type");counts.pointTypeChecks++;
}}
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=X[0][i],b=X[1][j],k=N(a.z)+N(b.z)-2n*dot(a.z,b.z);assert(k>0n,"positive");K.add(k);G=gcd(G,k);pairs[a.t][b.t].add(k);for(let s=0;s<8;s++)if(has(0,a.t,s)&&has(1,b.t,s)){assert(k%p[s]===0n,"shared");counts.sharedChecks++}for(const [c,h] of [[0,i],[1,j]]){let m=pins[c][h];m.set(k,(m.get(k)||0)+1)}counts.edges++}
let deficit=pins.flat().reduce((s,m)=>s+n-m.size,0),f=pins.map(a=>a.map(m=>Math.max(...m.values())));
assert(K.size===stats.K&&G===BigInt(stats.gcdK)&&G===1n&&R===BigInt(stats.rad)&&deficit===stats.deficit&&JSON.stringify(pairs.map(c=>c.map(s=>s.size)))===JSON.stringify(stats.pair),"metrics");
assert(Math.max(...f.flat())===stats.maxFiber&&JSON.stringify(f.map(a=>a.filter(k=>k>=3).length))===JSON.stringify(stats.pinsWith3),"fibers");
counts.configs++;
if(pat){let x=pat.x.map(BigInt),y=pat.y.map(BigInt),V=pat.V.map(z=>z.map(BigInt));assert(det(x,y)===M&&V.every(z=>N(z)===N(V[0]))&&gcd(N(V[0]),P*L)===1n,"pattern");assert(key(sub(V[1],V[0]))===key(x.map(v=>v*M))&&key(sub(V[2],V[0]))===key(y.map(v=>v*M)),"pattern step");counts.patterns++}
for(let w of W){
let c=w.c,a=w.pin.map(BigInt),T=w.targets.map(z=>z.map(BigInt)),k=BigInt(w.label);
for(let j=0;j<4;j++){
let u=rot(a,j),V=T.map(z=>rot(z,j));assert(sets[c].has(key(u))&&V.every(v=>sets[1-c].has(key(v))),"witness membership");
assert(new Set(V.map(key)).size===3,"targets distinct");for(let v of V){assert(N(sub(v,u))===k,"witness equality");counts.witnessEdges++}
let D=det(sub(V[1],V[0]),sub(V[2],V[0]));assert(abs(D)===S*M**3n,"sharp determinant");counts.triangleChecks++;counts.designatedPins++;
}
}
}
}
// Parity sharpening: independent enumeration over odd m and odd-norm residue cosets.
for(let m=1n;m<=19n;m+=2n){
let M=2n*m,groups=new Map();
for(let a=-70n;a<=70n;a++)for(let b=-70n;b<=70n;b++){
if(mod(a+b,2n)!==1n||gcd(gcd(a,b),m)!==1n)continue;let v=[a,b],id=key([mod(a,M),mod(b,M),N(v)]);if(!groups.has(id))groups.set(id,[]);groups.get(id).push(v)}
for(let F of groups.values()){if(F.length<3)continue;let D=0n;for(let x of F)for(let y of F){let z=N(sub(x,y));if(z>D)D=z}
assert(BigInt(F.length)*M**3n<=2n*M**3n+2n*D,"polygon parity");counts.parityPolygonChecks++;
for(let i=0;i<F.length;i++)for(let j=i+1;j<F.length;j++)for(let k=j+1;k<F.length;k++){let z=det(sub(F[j],F[i]),sub(F[k],F[i]));assert(z!==0n&&z%M**3n===0n&&D>=M**3n,"parity determinant");counts.parityTriples++}
}}
return counts;
}
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
