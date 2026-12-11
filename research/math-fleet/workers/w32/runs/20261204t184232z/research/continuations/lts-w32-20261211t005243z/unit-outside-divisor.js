function experiment(){
const mod=(a,p)=>(a%p+p)%p,abs=x=>x<0n?-x:x,assert=(x,m)=>{if(!x)throw Error(m)},norm=([a,b])=>a*a+b*b,mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],scale=([a,b],c)=>[a*c,b*c],sub=([a,b],[c,d])=>[a-c,b-d];
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function inv(a,p){let x=p,y=mod(a,p),r=0n,s=1n;while(y){let q=x/y;[x,y]=[y,x-q*y];[r,s]=[s,r-q*s]}assert(x===1n,"inverse");return mod(r,p)}
function prime(p){if(p<2)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true}
function factor(p){for(let b=1;b*b<p;b++){let a=Math.floor(Math.sqrt(p-b*b));if(a>=b&&a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("split factor")}
function crt(rows){let x=0n,m=1n;for(let [a,p] of rows){x+=m*mod((a-x)*inv(m,p),p);m*=p}return x}
function build(seed,T,L,searchOnly){
const ps=seed.flat().concat(T),q=ps.map(BigInt),f=ps.map(factor),R=seed.reduce((a,p)=>a*BigInt(p[0]),1n),S=seed.reduce((a,p)=>a*BigInt(p[1]),1n),Q=R*S*BigInt(T),b=BigInt(seed.length),m=1<<ps.length,allMask=m-1;
const rm=seed.reduce((a,p,i)=>a|(1<<(2*i)),0),sm=seed.reduce((a,p,i)=>a|(1<<(2*i+1)),0);
let axes=[];for(let mask=0;mask<m;mask++){let U=[1n,0n],rows=[];for(let i=0;i<ps.length;i++){let [a,v]=f[i];if(mask>>i&1)v=-v;U=mul(U,[a,v]);rows.push([mod(a*inv(v,q[i]),q[i]),q[i]])}const r=crt(rows);axes.push({U,r,x:r%2n===0n?r+2n*Q:r+Q})}
let candidates=[],eligibleByScale=[0,0];
for(let sc=0;sc<2;sc++){const c=sc?S:R,cm=sc?sm:rm,E=Q/c,em=allMask^cm;for(let h=0;h<m;h++){
let g=h^em;if(h>g)continue;
let C=[1n,0n],D=[1n,0n];for(let i=0;i<ps.length;i++){let [a,v]=f[i];if(h>>i&1)v=-v;if(cm>>i&1)C=mul(C,[a,v]);else D=mul(D,[a,v])}
const [a,v]=D;let k=mod(-inv(a*c*c,E),E);if(2n*k>E)k-=E;
if(16n*b*b*c*k*k>E*E)continue;
let delta=2n*v*c*c*k;assert(mod(delta,Q)===mod(axes[h].r-axes[g].r,Q),"inverse congruence");
const z=scale([-C[1],C[0]],c*k);
let x=axes[h].x,y=axes[g].x;if(delta>=0n)x=y+delta;else y=x-delta;
const high=x>y?x:y;const worst=high+2n*Q*BigInt(2*L-1);
if((worst*worst+1n)*b*b>Q**3n)continue;
assert(norm(z)*b*b<Q*Q,"pin cap");
candidates.push({h,g,sc,c,k,E,C,D,z,x,y,delta});eligibleByScale[sc]++;
}}
if(searchOnly)return {T,eligibleByScale,candidates:candidates.length};
candidates.sort((a,b)=>{let x=norm(a.z)-norm(b.z);return x<0n?-1:x>0n?1:a.h-b.h||a.sc-b.sc});
const used=new Set(),B=[],selected=[];for(const row of candidates){if(used.has(row.h)||used.has(row.g))continue;used.add(row.h);used.add(row.g);axes[row.h].x=row.x;axes[row.g].x=row.y;B.push({z:row.z,sc:row.sc,kind:"coupled"});selected.push(row)}
assert(selected.length>0,"at least one collision");
const n=L*m;for(let sc=0;sc<2;sc++){let c=sc?S:R;for(let j=1n;B.filter(z=>z.sc===sc).length<n/2;j++){let z=[2n*c*j,0n];if(gcd(j,Q/c)!==1n)continue;assert(norm(z)*b*b<Q*Q,"filler cap");B.push({z,sc,kind:"real filler"})}}
assert(B.length===n,"balanced B");
const shift=new Set(selected.map(x=>x.h));
let quotientChecks=0,witnesses=0;
for(let pin of B){let c=pin.sc?S:R;for(let p of q){
const t=mod(-f[q.indexOf(p)][0]*inv(f[q.indexOf(p)][1],p),p),v=mod(pin.z[0]+t*pin.z[1],p),w=mod(pin.z[0]-t*pin.z[1],p);
assert((v===0n&&w===0n)===(c%p===0n)&&((v!==0n&&w!==0n)===(c%p!==0n)),"U or Z only");quotientChecks++}}
const pts=[],ctrl=[];for(let h=0;h<m;h++)for(let j=0;j<L;j++){let x=axes[h].x+2n*Q*BigInt(j);pts.push(mul(axes[h].U,[x,1n]));ctrl.push(mul(axes[h].U,[x+(shift.has(h)?2n*Q*BigInt(L):0n),1n]))}
const bb=B.map(p=>scale(p.z,Q));
for(let i=0;i<selected.length;i++){let r=selected[i];for(let j=0;j<L;j++){
assert(norm(sub(pts[r.h*L+j],bb[i]))===norm(sub(pts[r.g*L+j],bb[i])),"coupled norm");
assert(norm(sub(ctrl[r.h*L+j],bb[i]))!==norm(sub(ctrl[r.g*L+j],bb[i])),"control breaks local witness");witnesses++}}
function palette(A){
assert(new Set(A.concat(bb).map(x=>x.join(","))).size===2*n,"disjoint");
let K=new Map(),g=0n,radius2=0n;for(let x of A.concat(bb)){if(norm(x)>radius2)radius2=norm(x)}
assert(radius2*b*b<=Q**4n,"raw radius cap");
for(let a of A)for(let b of bb){let d=norm(sub(a,b));assert(d>0n&&d%Q===0n,"normalized");d/=Q;g=gcd(g,d);K.set(d,(K.get(d)||0)+1)}
assert(g===1n,"primitive");let histogram={};for(let x of K.values())histogram[x]=(histogram[x]||0)+1;return {K:K.size,gcd:String(g),histogram,rawRadiusSquared:String(radius2),radiusRatio:Number(radius2)/Number(Q**4n)}}
const p=palette(pts),control=palette(ctrl);
return {seed,T,L,Q:String(Q),n,eligibleByScale,selected:selected.map(r=>({h:r.h,g:r.g,scale:r.sc,k:String(r.k),D:r.D.map(String),C:r.C.map(String),z:r.z.map(String),x:String(r.x),y:String(r.y)})),witnesses,quotientChecks,constructed:p,control,mixedEdges:2*n*n}
}
return [[[5,13]],[[5,13],[101,109]],[[5,13],[101,109],[1009,1013]]].map(seed=>{
let L=3,history=[],T=Math.max(101,...seed.flat())+1,chosen=null;
while(history.length<600){if(T%4===1&&prime(T)){let r=build(seed,T,L,true);history.push(r);if(r.eligibleByScale[0]>0&&r.eligibleByScale[1]>0){chosen=T;break}}T++}
if(chosen===null){let first=history.find(r=>r.candidates>0);if(first)chosen=first.T}
return {seed,L,searchTrials:history.length,history,configuration:chosen===null?null:build(seed,chosen,L,false)}
})
}
console.log(JSON.stringify(experiment(),null,2));
