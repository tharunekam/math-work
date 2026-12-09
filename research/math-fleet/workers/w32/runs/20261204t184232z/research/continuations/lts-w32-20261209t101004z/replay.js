const replay = function replay(d){
const ps=d.primes.map(BigInt),q=ps.reduce((a,b)=>a*b,1n),pi=d.generators.map(z=>z.map(BigInt));
const gcd=(a,b)=>{while(b!==0n){let t=a%b;a=b;b=t}return a<0n?-a:a};
const sq=([x,y])=>x*x+y*y;
let pairs=0,slots=0,affine=0,graphChecks=0,collisionChecks=0,subperiod=0,cases=[];
for(const c of d.cases){
const s=c.stat, n=s.n, same=ps.map((_,l)=>s.scheme==="common-all"||l<9&&(s.scheme==="common-small"||s.scheme==="diagonal"&&l%4!==0||s.scheme==="one"&&l!==0)), C=ps.reduce((x,p,l)=>same[l]?x*p:x,1n);
const unpack=(p,color)=>({z:p.xy.map(BigInt),i:p.row,j:p.large,sel:p.selected,full:ps.map((_,l)=>l<9?(color===0?Math.floor(l/3)===p.row:l%3===p.row):l-9!==p.large)});
const A=c.A.map(p=>unpack(p,0)),B=c.B.map(p=>unpack(p,1));let maxN=0n;
if(A.length!==n||B.length!==n||new Set([...A,...B].map(p=>p.z.join(","))).size!==2*n)throw Error("sizes/disjoint");
for(const [color,S] of [A,B].entries())for(const a of S){
const [x,y]=a.z;if(((x+y)%2n+2n)%2n!==BigInt(color))throw Error("parity");if(sq(a.z)>maxN)maxN=sq(a.z);
for(let l=0;l<ps.length;l++){const p=ps[l], [u,v]=pi[l],w=color===0||same[l]?v:-v;
if((x*w-y*u)%p!==0n||((x%p===0n&&y%p===0n)!==a.full[l]))throw Error("type");
if(a.sel.includes(l)){const v2=same[l]||((color===0)!==a.full[l])?v:-v;const X=x*u+y*v2,Y=y*u-x*v2;if(X%p||Y%p||((X/p-1n)*v2-(Y/p)*u)%p)throw Error("affine");affine++}}
}
let labelMap=new Map(),classes=new Map(),fm=new Map(),g=0n,both=0,shared=0,pa=A.map(()=>new Set()),pb=B.map(()=>new Set());
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=A[i],b=B[j], [x,y]=a.z,[u,v]=b.z,D=sq(a.z)+sq(b.z)-2n*(x*u+y*v);if(D<=0n||D%C)throw Error("label");let k=D/C;g=gcd(g,k);pa[i].add(k);pb[j].add(k);let type= a.i+","+a.j+":"+b.i+","+b.j,cs=classes.get(type)||new Set();cs.add(k);classes.set(type,cs);
let ls=labelMap.get(k)||new Set();ls.add(type);labelMap.set(k,ls);let f=0,one=false,two=false,z1=false,z2=false;
for(let l=0;l<ps.length;l++){let p=ps[l],af=a.full[l],bf=b.full[l];if(!same[l]){if((k%p!==0n)!==(!af&&!bf))throw Error("decode");if(k%p!==0n)f|=1<<l}if(af&&bf){if(D%(p*p))throw Error("shared");if(l<9)z1=true;else z2=true}if(af!==bf&&D%(p*p)===0n){if(af)one=true;else two=true}slots++}
if(one&&two)both++;if(z1&&z2)shared++;const fs=fm.get(f)||new Set();fs.add(type);fm.set(f,fs);pairs++}
const stat={scheme:s.scheme,forced:s.forced,n,K:labelMap.size,gcd:String(g),both,shared,minPin:Math.min(...[...pa,...pb].map(x=>x.size)),typeSum:[...classes.values()].reduce((x,a)=>x+a.size,0),crossLabels:[...labelMap.values()].filter(x=>x.size>1).length,fingerprintClasses:fm.size,maxFingerprintAmbiguity:Math.max(...[...fm.values()].map(x=>x.size)),maxN:String(maxN)};
for(const k of Object.keys(stat))if(stat[k]!==s[k])throw Error("mismatch "+k);if(4n*maxN<q*q)subperiod+=n*n;cases.push(stat)
}
let graphStats=[];
for(let t of [2,3,4]){let good=0,smallest=t*t,maxAmb=0;for(let mask=0;mask<2**(t*t);mask++){const G=(i,j)=>!!(mask&(1<<(t*i+j))),rows=Array.from({length:t},(_,i)=>Array.from({length:t},(_,j)=>j).filter(j=>G(i,j))),cols=Array.from({length:t},(_,j)=>Array.from({length:t},(_,i)=>i).filter(i=>G(i,j)));const M=new Map();
for(let i=0;i<t;i++)for(let j=0;j<t;j++){let f=0;for(let r=0;r<t;r++)for(let c=0;c<t;c++)if(G(r,c)&&r!==i&&c!==j)f|=1<<(t*r+c);let s=M.get(f)||[];s.push([i,j]);M.set(f,s)}
for(let group of M.values())for(let [i,j] of group)for(let [ii,jj] of group){if(rows[i].length>=2&&i!==ii||cols[j].length>=2&&j!==jj)throw Error("degree rigidity");collisionChecks++}
if(rows.every(x=>x.length)&&cols.every(x=>x.length)){
good++;let lr=rows.map(x=>x.filter(j=>cols[j].length===1).length),lc=cols.map(x=>x.filter(i=>rows[i].length===1).length),s=rows.filter(x=>x.length===1&&cols[x[0]].length===1).length,loss=[...lr,...lc].reduce((a,x)=>a+Math.max(0,x-1),0)+s*(s-1)/2,amb=Math.max(1,...lr,...lc,s>=2?2:1);
if(M.size!==t*t-loss||Math.max(...[...M.values()].map(x=>x.length))!==amb)throw Error("classification");smallest=Math.min(smallest,M.size);maxAmb=Math.max(maxAmb,amb);
}graphChecks++}graphStats.push({t,graphs:2**(t*t),nonisolated:good,minimumFingerprints:smallest,maxAmbiguity:maxAmb})}
return {pairs,slots,affine,subperiod,graphChecks,collisionChecks,graphStats,cases};
};
const d = require('./mixed-orientation.json');
console.log(JSON.stringify(replay(d),null,2));
