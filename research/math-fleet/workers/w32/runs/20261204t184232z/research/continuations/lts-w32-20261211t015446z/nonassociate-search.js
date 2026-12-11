function experiment(){
const mod=(x,m)=>(x%m+m)%m,abs=x=>x<0n?-x:x,norm=([a,b])=>a*a+b*b,mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],scale=([a,b],c)=>[a*c,b*c],sub=([a,b],[c,d])=>[a-c,b-d],key=z=>z.join(",");
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function inv(a,m){let x=m,y=mod(a,m),r=0n,s=1n;while(y){let q=x/y;[x,y]=[y,x-q*y];[r,s]=[s,r-q*s]}if(x!==1n)throw Error("inv");return mod(r,m)}
function sqrt(n){if(n<0n)return -1n;if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
function factor(p){for(let b=1;b*b<p;b++){let a=Math.floor(Math.sqrt(p-b*b));if(a>=b&&a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("factor")}
function crt(rows){let x=0n,m=1n;for(let [a,p] of rows){x+=m*mod((a-x)*inv(m,p),p);m*=p}return x}
function centered(x,m){x=mod(x,m);return 2n*x>m?x-m:x}
function orbit(w){return [abs(w[0]),abs(w[1])].sort((x,y)=>x<y?-1:x>y?1:0).join(",")}
function build(seed,T,L,limit){
const ps=seed.flat().concat(T),q=ps.map(BigInt),f=ps.map(factor),R=seed.reduce((a,p)=>a*BigInt(p[0]),1n),S=seed.reduce((a,p)=>a*BigInt(p[1]),1n),Q=R*S*BigInt(T),b=BigInt(seed.length),m=1<<ps.length,all=m-1,rm=seed.reduce((a,p,i)=>a|(1<<(2*i)),0),sm=seed.reduce((a,p,i)=>a|(1<<(2*i+1)),0),cap=sqrt(Q**3n/(b*b)-1n);
const axes=[];for(let h=0;h<m;h++){let U=[1n,0n],rows=[];for(let i=0;i<ps.length;i++){let [a,v]=f[i];if(h>>i&1)v=-v;U=mul(U,[a,v]);rows.push([mod(a*inv(v,q[i]),q[i]),q[i]])}let r=crt(rows);axes.push({U,r,x:r%2n===0n?r:r+Q})}
let candidates=[],tested=0,squares=0,pins=0,eligible=[0,0],halt=false;
for(let sc=0;sc<2&&!halt;sc++){let M=sc?S:R,cm=sc?sm:rm,E=Q/M;for(let h=0;h<m&&!halt;h++){let g=h^(all^cm);if(h>g)continue;let C=[1n,0n],D=[1n,0n];for(let i=0;i<ps.length;i++){let [a,v]=f[i];if(h>>i&1)v=-v;if(cm>>i&1)C=mul(C,[a,v]);else D=mul(D,[a,v])}
let [u,v]=C;let ellmax=sqrt(M)/b+1n;let found=false;
for(let ell=1n;ell<=ellmax&&!found&&!halt;ell++)for(let sign of [1n,-1n]){
let target=E*ell*sign,wx=centered(target*inv(u,abs(v)),abs(v)),wy=(target-u*wx)/v;
// closest along direction (-v,u), use exact rounded integer
let t0=((-v*wx+u*wy)*2n+M)/(2n*M); // approximate, at most one off
let maxT=E/(b*sqrt(M))+2n, step=maxT>150n?maxT/150n:1n;
for(let j=-maxT;j<=maxT&&!found&&!halt;j+=step){let w=[wx+v*(t0+j),wy-u*(t0+j)],z=scale(w,M);
if(norm(z)*b*b>Q*Q)continue;
let clean=true;for(let i=0;i<q.length;i++)if(M%q[i]!==0n){let p=q[i],t=mod(-f[i][0]*inv(f[i][1],p),p);if(mod(z[0]+t*z[1],p)===0n||mod(z[0]-t*z[1],p)===0n){clean=false;break}}if(!clean)continue;
pins++;let H=mul(conj(axes[h].U),z),G=mul(conj(axes[g].U),z),vh=1n-H[1],vg=1n-G[1],delta=vg*vg-vh*vh;if(delta===0n)continue;
if(mod((axes[h].x-H[0])**2n+vh*vh-(axes[g].x-G[0])**2n-vg*vg,Q)!==0n)throw Error("residue");
let base=axes[h].x-2n*Q*((cap+axes[h].x)/(2n*Q));
for(let x=base;x<=cap&&x+2n*Q*BigInt(L-1)<=cap;x+=2n*Q){
if(++tested>limit){halt=true;break}let rh=[x-H[0],vh],sq=norm(rh)-vg*vg;if(sq<0n)continue;let root=sqrt(sq);if(root*root!==sq)continue;squares++;
for(let s of [root,-root]){let y=s+G[0];if(abs(y)>cap||abs(y+2n*Q*BigInt(L-1))>cap||mod(y-axes[g].x,2n*Q)!==0n||orbit(rh)===orbit([s,vg]))continue;
candidates.push({h,g,sc,M,E,C,D,z,x,y,rh,rg:[s,vg]});eligible[sc]++;found=true;break}
if(found)break
}
}
}
}}
const used=new Set(),pinUsed=new Set(),selected=[],B=[];
for(let row of candidates){if(used.has(row.h)||used.has(row.g)||pinUsed.has(key(row.z)))continue;used.add(row.h);used.add(row.g);pinUsed.add(key(row.z));selected.push(row);axes[row.h].x=row.x;axes[row.g].x=row.y;B.push({z:row.z,sc:row.sc})}
if(!selected.length)return {seed,T,Q:String(Q),tested,pins,squares,eligible,halt,selected:0};
const n=m*L;for(let sc=0;sc<2;sc++){let c=sc?S:R;for(let j=1n;B.filter(p=>p.sc===sc).length<n/2;j++){let z=[2n*c*j,0n];if(gcd(j,Q/c)!==1n||pinUsed.has(key(z)))continue;if(norm(z)*b*b>Q*Q)throw Error("fill cap");B.push({z,sc});pinUsed.add(key(z))}}
let A=[],control=[],shift=new Set(selected.map(r=>r.h));for(let h=0;h<m;h++)for(let j=0;j<L;j++){let x=axes[h].x+2n*Q*BigInt(j),xc=x;if(shift.has(h)){let k=x+2n*Q*BigInt(L);xc=abs(k)<=cap?k:x-2n*Q*BigInt(L)}A.push(mul(axes[h].U,[x,1n]));control.push(mul(axes[h].U,[xc,1n]))}
let bb=B.map(p=>scale(p.z,Q));
function palette(aa){let labels=new Map(),g=0n,rad=0n,pinned=0,nonorbit=0; if(new Set(aa.concat(bb).map(key)).size!==2*n)throw Error("disjoint");for(let p of aa.concat(bb))if(norm(p)>rad)rad=norm(p);for(let z of bb){let local=new Map();for(let a of aa){let d=norm(sub(a,z));if(d%Q)throw Error("normalize");d/=Q;g=gcd(g,d);labels.set(d,(labels.get(d)||0)+1);let o=orbit(sub(a,z)); // raw axis-rotated coordinates not normalized orbit; separately count exact labels
local.set(d,(local.get(d)||0)+1)}for(let v of local.values())if(v>1)pinned+=v*(v-1)/2}let hist={};for(let v of labels.values())hist[v]=(hist[v]||0)+1;return {K:labels.size,gcd:String(g),radiusSquared:String(rad),pinnedPairs:pinned,hist}}
const out={seed,T,L,Q,n,tested,pins,squares,eligible,halt,selected,axes:axes.map(a=>({U:a.U,x:a.x})),B,constructed:palette(A),control:palette(control)};return JSON.parse(JSON.stringify(out,(_,v)=>typeof v==="bigint"?String(v):v))
}
return [101,109,113,137,149,157,173,181,193,197].filter(t=>t!==109||true).map(t=>build([[5,13]],t,3,250000))
}
console.log(JSON.stringify(experiment(),null,2));
