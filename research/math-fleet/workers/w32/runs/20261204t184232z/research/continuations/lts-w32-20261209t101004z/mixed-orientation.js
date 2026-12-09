const experiment = function experiment(){
const ps=[5,13,17,29,37,41,53,61,73,10009,10037,10061].map(BigInt);
const pi=ps.map(p=>{for(let x=1n;x*x<p;x++)for(let y=1n;y*y<=p-x*x;y++)if(x*x+y*y===p)return [x,y];throw Error("split")});
const prod=xs=>xs.reduce((a,b)=>a*b,1n),q=prod(ps),mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],norm=([a,b])=>a*a+b*b,conj=([a,b])=>[a,-b],mod=(x,p)=>(x%p+p)%p;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
const inv=(a,p)=>{a=mod(a,p);let [r,s,u,v]=[p,a,0n,1n];while(s){const k=r/s;[r,s]=[s,r-k*s];[u,v]=[v,u-k*v]}if(r!==1n)throw Error("inv");return mod(u,p)};
const div=(a,b)=>{let [x,y]=mul(a,conj(b)),d=norm(b);if(x%d||y%d)throw Error("div");return [x/d,y/d]};
const res=(z,w,p)=>mod(z[0]-z[1]*w[0]*inv(w[1],p),p);
const rd=(x,d)=>x>=0n?(2n*x+d)/(2n*d):-rd(-x,d);
const selected=[[],[]];
for(let i=0;i<3;i++){let a=[],b=[];for(let j=0;j<2;j++){a.push(3*i+j);b.push(3*j+i)}for(let j=0;j<3;j++){a.push(3*[0,1,2].find(r=>r!==i&&r!==2)+j);b.push(3*j+[0,1,2].find(c=>c!==i&&c!==2))}selected[0].push(a);selected[1].push(b)}
let cases=[];
for(const scheme of ["opposite","diagonal","one","common-small","common-all"]){
const same=ps.map((_,l)=>scheme==="common-all"||l<9&&(scheme==="common-small"||scheme==="diagonal"&&l%4!==0||scheme==="one"&&l!==0));
const C=prod(ps.filter((_,l)=>same[l]));
function pointSet(color,forced,quota){
let out=[];
for(let i=0;i<3;i++)for(let j=0;j<3;j++){
const full=ps.map((_,l)=>l<9?(color===0?Math.floor(l/3)===i:l%3===i):l-9!==j),sel=forced?selected[color][i]:[];
let g=[1n,0n],m=[1n,0n],u=[0n,0n];
for(let l=0;l<ps.length;l++)g=mul(g,full[l]?[ps[l],0n]:color===0||same[l]?pi[l]:conj(pi[l]));
for(let l of sel){const p=ps[l],w=same[l]||((color===0)!==full[l])?pi[l]:conj(pi[l]);const a=inv(res(div(g,w),w,p),p),t=mod((a-res(u,w,p))*inv(res(m,w,p),p),p);u=add(u,mul(m,[t,0n]));m=mul(m,w)}
const L=mul(g,m),D=norm(L),z=mul(g,u),[a,b]=mul(z,conj(L)),o=sub(z,mul(L,[rd(a,D),rd(b,D)]));if(D!==q*prod(ps.filter((_,l)=>full[l]))*prod(sel.map(l=>ps[l])))throw Error("norm");
let cand=[];for(let x=-7;x<=7;x++)for(let y=-7;y<=7;y++){const v=add(o,mul(L,[BigInt(x),BigInt(y)]));if(mod(v[0]+v[1],2n)!==BigInt(color))continue;if(ps.some((p,l)=>(v[0]%p===0n&&v[1]%p===0n)!==full[l]))continue;cand.push(v)}
cand.sort((a,b)=>{const d=norm(a)-norm(b);return d<0n?-1:d>0n?1:a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:1});if(cand.length<quota)throw Error("quota");
for(const v of cand.slice(0,quota))out.push({v,full,sel,i,j})
}return out}
for(const forced of [false,true])for(const quota of [2,4,8,16]){
const A=pointSet(0,forced,quota),B=pointSet(1,forced,quota),n=A.length;
if(new Set([...A,...B].map(a=>a.v.join(","))).size!==2*n)throw Error("duplicates");
let labels=new Map(),g=0n,both=0,shared=0,maxN=0n,pins=A.map(()=>new Set()),pins2=B.map(()=>new Set()),types=new Map(),finger=new Map();
for(const a of [...A,...B])if(norm(a.v)>maxN)maxN=norm(a.v);
for(let i=0;i<n;i++)for(let j=0;j<n;j++){
const a=A[i],b=B[j],d=norm(sub(a.v,b.v));if(d%C)throw Error("common divisor");const k=d/C;
g=gcd(g,k);pins[i].add(k);pins2[j].add(k);const type= a.i+","+a.j+":"+b.i+","+b.j;let t=types.get(type)||new Set();t.add(k);types.set(type,t);let ls=labels.get(k)||{count:0,types:new Set()};ls.count++;ls.types.add(type);labels.set(k,ls);
let f=0,x=false,y=false,s1=false,s2=false;
for(let l=0;l<ps.length;l++){const p=ps[l],af=a.full[l],bf=b.full[l];if(!same[l]){if((d%p!==0n)!==(!af&&!bf))throw Error("fingerprint");if(d%p!==0n)f|=1<<l}
if(af&&bf){if(d%(p*p))throw Error("shared");if(l<9)s1=true;else s2=true}
if(af!==bf&&d%(p*p)===0n){if(af)x=true;else y=true}}
if(x&&y)both++;if(s1&&s2)shared++;let ff=finger.get(f)||new Set();ff.add(type);finger.set(f,ff)
}
if(shared!==n*n||forced&&both!==n*n)throw Error("cover");
const typeSum=[...types.values()].reduce((s,t)=>s+t.size,0),crossLabels=[...labels.values()].filter(x=>x.types.size>1).length;
const stat={scheme,forced,quota,n,K:labels.size,gcd:String(g),C:String(C),both,shared,minPin:Math.min(...[...pins,...pins2].map(s=>s.size)),maxMultiplicity:Math.max(...[...labels.values()].map(s=>s.count)),typeSum,crossLabels,crossDeficit:typeSum-labels.size,fingerprintClasses:finger.size,maxFingerprintAmbiguity:Math.max(...[...finger.values()].map(s=>s.size)),maxN:String(maxN),radiusOverPeriod:Math.sqrt(Number(maxN))/Number(q)};
cases.push({stat,A:A.map(a=>({xy:a.v.map(String),row:a.i,large:a.j,selected:a.sel})),B:B.map(a=>({xy:a.v.map(String),row:a.i,large:a.j,selected:a.sel}))})
}}
return {q:String(q),primes:ps.map(String),generators:pi.map(z=>z.map(String)),selected,cases};
};
console.log(JSON.stringify(experiment(),null,2));
