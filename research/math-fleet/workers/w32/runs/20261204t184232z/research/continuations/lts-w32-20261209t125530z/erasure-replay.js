const fs=require('fs');
function replay(data){
const N=([x,y])=>x*x+y*y,D=([x,y],[u,v])=>x*u+y*v,K=z=>z.join(","),O=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]],dist=(a,b)=>N(a)+N(b)-2n*D(a,b),abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
const ret={configs:0,mixedPairs:0,primeCoverage:0,orientationTests:0,chosenWitnesses:0,representativeOverlapPairs:0,double:0,single:0,triple:0,erasedPinOrbitCount:0};
for(const r of data){
const ps=r.ps.map(BigInt),gs=r.gs.map(z=>z.map(BigInt)),q=ps.reduce((a,b)=>a*b,1n);
const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
for(const s of r.cases){
for(const h of s.chosen){const a=h.a.map(BigInt),b=h.b.map(BigInt),c=h.c.map(BigInt),U=new Set(O(b).map(z=>dist(a,z))),V=new Set(O(c).map(z=>dist(a,z))),common=[...U].filter(k=>V.has(k)).sort();if(common.length!==2||K(common)!==K(h.labels.map(BigInt).sort()))throw Error("witness");ret.chosenWitnesses++}
for(const [f,m] of [["initial","baseline"],["A","final"]]){
const A=s[f].map(c=>c.map(t=>t.map(z=>z.map(BigInt)))),P=A.map(c=>c.flat().flatMap(O)),n=P[0].length;
if(P[1].length!==n||new Set(P.flat().map(K)).size!==2*n)throw Error("size");
let erased=0,rad=0n;
for(let c=0;c<2;c++)for(let t=0;t<4;t++)for(const z of A[c][t]){
if(4n*N(z)>=q||abs(z[0]+z[1])%2n!==BigInt(c))throw Error("radius");
if(N(z)>rad)rad=N(z);let e=0;
for(let i=0;i<8;i++){const [u,v]=gs[i],[x,y]=z,p=ps[i],selected=(x*u+y*v)%p===0n&&(y*u-x*v)%p===0n,extra=(x*u-y*v)%p===0n&&(y*u+x*v)%p===0n;if(selected!==full(c,t,i)||extra&&!selected)throw Error("type");if(extra)e++;ret.orientationTests++}
if(e)erased++;
}
let G=0n,palette=new Map(),pins=P.map(c=>c.map(()=>new Set()));
for(let i=0;i<n;i++)for(let j=0;j<n;j++){const v=dist(P[0][i],P[1][j]),t=Math.floor(i/(n/4)),u=Math.floor(j/(n/4));if(v<=0n||v%ps[2*(t>>1)+(u>>1)]||v%ps[4+2*(t&1)+(u&1)])throw Error("coverage");G=gcd(G,v);palette.set(v,(palette.get(v)||0)+1);pins[0][i].add(v);pins[1][j].add(v);ret.mixedPairs++;ret.primeCoverage+=2}
const overlap=[0,0,0,0,0];
for(let c=0;c<2;c++)for(const a of A[c].flat()){
const labs=A[1-c].flat().map(b=>new Set(O(b).map(z=>dist(a,z))));for(let i=0;i<labs.length;i++)for(let j=0;j<i;j++){let k=0;for(const v of labs[i])if(labs[j].has(v))k++;overlap[k]++;ret.representativeOverlapPairs++}
}
const mm=s[m],sizes=pins.flat().map(t=>t.size);
if(mm.K!==palette.size||BigInt(mm.gcd)!==G||BigInt(mm.rad)!==rad||mm.erased!==erased||mm.pinDeficit!==2*n*n-sizes.reduce((a,b)=>a+b,0)||mm.minPin!==Math.min(...sizes)||mm.maxPin!==Math.max(...sizes)||mm.maxFiber!==Math.max(...palette.values())||K(overlap)!==K(mm.over))throw Error("metric");
ret.double+=overlap[2];ret.single+=overlap[1];ret.triple+=overlap[3];ret.erasedPinOrbitCount+=erased;ret.configs++;
}
}
}
return ret;
}
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(__dirname+'/erasure-double.json','utf8'))),null,2));
