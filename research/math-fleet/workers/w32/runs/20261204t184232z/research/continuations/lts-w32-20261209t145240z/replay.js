// Independent readback replay: expanded scalar products, split coordinates, radial partition.
function replay(erasure,shell){
const B=BigInt,N=([x,y])=>x*x+y*y,D=([x,y],[u,v])=>x*u+y*v,d=(a,b)=>N(a)+N(b)-2n*D(a,b),abs=x=>x<0n?-x:x,key=z=>z.join(","),rot=([x,y])=>[-y,x],orbit=z=>[z,rot(z),[-z[0],-z[1]],[z[1],-z[0]]],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],mod=(x,p)=>(x%p+p)%p;
const max=a=>a.reduce((x,y)=>x>y?x:y,0n),prod=a=>a.reduce((x,y)=>x*y,1n);function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function pow(a,e,p){let v=1n,b=a%p;for(let t=e.toString(2),i=0;i<t.length;i++){v=v*v%p;if(t[i]==="1")v=v*b%p}return v}
const stats={configs:0,edges:0,typeChecks:0,fullPairs:0,fullEdges:0,radialCellChecks:0,pinnedFiberChecks:0,normLevelChecks:0,primeCertificates:0,shellCases:0,shellIdentities:0,strictControls:0,sameCapImprovements:0,maxFullCloud:0,maxBilateralFiber:0};
function check(b,msg){if(!b)throw Error(msg)}
function validate(r,X,expected,kind,erased){
const ps=r.ps.map(B),gs=r.gs.map(g=>g.map(B)),Q=B(r.Q),ids=ps.map((_,i)=>i),rs=ps.map((p,i)=>mod(gs[i][0]*pow(gs[i][1],p-2n,p),p));
check(prod(ps)===Q&&gs.every((z,i)=>N(z)===ps[i]&&mod(rs[i]*rs[i]+1n,ps[i])===0n),"split");
const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
const E=(c,t)=>erased&&t===0?(c===0?[1,5]:[2,6]):[];
const points=X.map((c,ci)=>c.flatMap((cloud,t)=>cloud.flatMap(o=>(kind==="orbit"?orbit(o.z.map(B)):[o.map(B)]).map(z=>({z,t,E:kind==="orbit"?o.E:E(ci,t)})))));
const n=points[0].length,rad=max(points.flat().map(a=>N(a.z))),labels=new Map(),pins=points.map(c=>c.map(()=>new Set())),pairs=new Map();
check(n===expected.n&&points[1].length===n&&new Set(points.flat().map(a=>key(a.z))).size===2*n,"disjoint");
check(rad===B(expected.rad??expected.R)&&4n*rad<Q,"radius");
for(let c=0;c<2;c++)for(const a of points[c]){check(N(a.z)>0n&&mod(a.z[0]+a.z[1],2n)===B(c),"parity");
for(let i=0;i<8;i++){let [x,y]=a.z,root=rs[i],p=ps[i];check((mod(x-root*y,p)===0n)===full(c,a.t,i),"selected");check((mod(x+root*y,p)===0n)===a.E.includes(i),"complement");stats.typeChecks++}}
let G=0n;for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=points[0][i],b=points[1][j],k=d(a.z,b.z);check(k>0n,"positive");G=gcd(G,k);labels.set(k,(labels.get(k)||0)+1);pins[0][i].add(k);pins[1][j].add(k);stats.edges++;
for(let ii of [2*(a.t>>1)+(b.t>>1),4+2*(a.t&1)+(b.t&1)])check(k%ps[ii]===0n,"coverage");
if(ids.every(i=>!full(0,a.t,i)||full(1,b.t,i)||a.E.includes(i))&&ids.every(i=>!full(1,b.t,i)||full(0,a.t,i)||b.E.includes(i))){const k2=a.t+","+b.t;if(!pairs.has(k2))pairs.set(k2,{A:new Set(),B:new Set(),K:new Set(),edges:0});let q=pairs.get(k2);q.A.add(i);q.B.add(j);q.K.add(k);q.edges++;stats.fullEdges++}
}
check(G===B(expected.G)&&G===1n&&labels.size===expected.K,"palette");
if(kind==="orbit"){check(2*n*n-pins.flat().reduce((a,b)=>a+b.size,0)===expected.pinDeficit&&Math.min(...pins.flat().map(s=>s.size))===expected.minPin,"pins");check([...pairs.values()].reduce((a,b)=>a+b.edges,0)===expected.fullEdges,"full edges")}
else check(JSON.stringify(pins.map(c=>c.map(s=>s.size)))===JSON.stringify(expected.fullPinSizes),"shell pins");
for(const [id,q] of pairs){let [t,s]=id.split(",").map(Number),P=prod(ids.filter(i=>full(0,t,i)&&!full(1,s,i)).map(i=>ps[i])),L=prod(ids.filter(i=>full(1,s,i)&&!full(0,t,i)).map(i=>ps[i])),S=prod(ids.filter(i=>full(0,t,i)&&full(1,s,i)).map(i=>ps[i]));
let A=[...q.A].map(i=>points[0][i]),B1=[...q.B].map(i=>points[1][i]);check(q.edges===A.length*B1.length,"cartesian");stats.fullPairs++;stats.maxFullCloud=Math.max(stats.maxFullCloud,Math.min(A.length,B1.length));
const data=(X,div,m)=>{let map=new Map();return X.map(a=>{let v=N(a.z);check(v%div===0n,"quotient norm");v/=div;let r=v%m;if(!map.has(r))map.set(r,{size:0,levels:new Set()});let h=map.get(r);h.size++;h.levels.add(v);return {...a,v,r}}).map((a,i,all)=>({...a,cls:map.get(a.r)}))};
let aa=data(A,S*P*P,L),bb=data(B1,S*L*L,P),cells=new Map(),counts=new Map();
for(const a of aa)for(const b of bb){let k=d(a.z,b.z);check(k%S===0n,"norm division");let v=k/S;
check(v%P===L*L*b.r%P&&v%L===P*P*a.r%L,"radial residue");
const id=a.r+","+b.r;if(counts.has(k))check(counts.get(k)===id,"label disjoint");counts.set(k,id);
if(!cells.has(id))cells.set(id,{a:a.cls,b:b.cls,K:new Set()});cells.get(id).K.add(k);stats.radialCellChecks++;}
let lower=0;for(const c of cells.values()){let l=Math.max(Math.ceil(c.a.size/(2*c.a.levels.size)),Math.ceil(c.b.size/(2*c.b.levels.size)));check(c.K.size>=l,"cell lower");lower+=l}
check(q.K.size===counts.size&&q.K.size>=lower,"partition");
let pinMax=0;for(const [X,Y] of [[aa,bb],[bb,aa]])for(const a of X){let h=new Map();for(const b of Y){let k=d(a.z,b.z);if(!h.has(k))h.set(k,new Map());let levels=h.get(k);levels.set(b.v,(levels.get(b.v)||0)+1)}
for(const levels of h.values()){let m=0;for(const v of levels.values()){check(v<=2,"two circle points");m+=v;stats.normLevelChecks++}check(m<=2*levels.size,"fiber capacity");stats.pinnedFiberChecks++;pinMax=Math.max(pinMax,m)}}
if(kind==="orbit"){const e=expected.details.find(x=>x.t===t&&x.s===s);check(e&&e.K===q.K.size&&e.lower===lower&&e.pinMax===pinMax,"details")}
if(kind==="shell"&&erased){stats.maxBilateralFiber=Math.max(stats.maxBilateralFiber,pinMax);check(pinMax===2**r.k,"max shell fiber")}
}
stats.configs++;if(!erased)stats.strictControls++;
return labels;
}
for(const r of erasure)for(const c of r.cases){validate(r,c.initial,c.baseline,"orbit",false);validate(r,c.A,c.final,"orbit",true);if(B(c.final.rad)<=B(c.baseline.rad)&&c.final.K<c.baseline.K)stats.sameCapImprovements++;}
for(const r of shell){for(const c of r.certs){let p=B(c.p),k=B(c.k),a=B(c.a),t=1n<<B(c.m);check(k%2n===1n&&k<t&&p===k*t+1n&&pow(a,(p-1n)/2n,p)===p-1n&&N(c.g.map(B))===p,"Proth");stats.primeCertificates++}
let control=validate(r,r.control,r.baseline,"shell",false),labels=validate(r,r.actual,r.final,"shell",true);
let W=r.W.map(z=>z.map(B)),A=r.actual[0][0].map(z=>z.map(B)),B1=r.actual[1][0].map(z=>z.map(B)),g=mul(r.gs[0].map(B),r.gs[4].map(B)),S=N(g),w=W[0],special=S*N(w),K=new Set(),m=W.length;
check(new Set(W.map(key)).size===m&&W.every(z=>N(z)===N(w)),"common norm");for(let i=0;i<m;i++)for(let j=0;j<m;j++){let v=[W[i][0]+W[j][0]-w[0],W[i][1]+W[j][1]-w[1]],k=d(A[i],B1[j]);check(k===S*N(v),"shell identity");if(i===0||j===0)check(k===special,"reciprocal fiber");K.add(k);stats.shellIdentities++}
check(K.size===m*(m+1)/2-m+1&&K.size===r.final.shellK&&labels.get(special)===2*m-1&&r.final.specialMultiplicity===2*m-1,"shell attained exact count");check(B(r.final.R)<=B(r.baseline.R),"same cap");stats.shellCases++;
}
return stats;
}

const fs=require('fs');console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(__dirname+'/bilateral-erasure.json')),JSON.parse(fs.readFileSync(__dirname+'/bilateral-shell.json'))),null,2));
