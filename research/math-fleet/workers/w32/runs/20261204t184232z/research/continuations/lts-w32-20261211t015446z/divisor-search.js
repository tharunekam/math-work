function divisorExperiment(){
const mod=(a,m)=>(a%m+m)%m,abs=a=>a<0n?-a:a,norm=([a,b])=>a*a+b*b,mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],scale=([a,b],c)=>[a*c,b*c],sub=([a,b],[c,d])=>[a-c,b-d],key=z=>z.join(",");
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function inv(a,m){let x=m,y=mod(a,m),r=0n,s=1n;while(y){let q=x/y;[x,y]=[y,x-q*y];[r,s]=[s,r-q*s]}if(x!==1n)throw Error("inv");return mod(r,m)}
function sqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
function factor(p){for(let b=1;b*b<p;b++){let a=Math.floor(Math.sqrt(p-b*b));if(a>=b&&a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("factor")}
function crt(rows){let x=0n,m=1n;for(let [a,p] of rows){x+=m*mod((a-x)*inv(m,p),p);m*=p}return x}
function centered(x,m){x=mod(x,m);return 2n*x>m?x-m:x}
function orbit(w){return [abs(w[0]),abs(w[1])].sort((x,y)=>x<y?-1:x>y?1:0).join(",")}
function divisors(H){let n=abs(H),ds=[1n];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){if(n%p)continue;let old=ds.slice(),power=1n;while(n%p===0n){n/=p;power*=p;ds.push(...old.map(x=>x*power))}}if(n>1n)ds.push(...ds.map(x=>x*n));return ds}
function build(seed,T,L,sample){
const ps=seed.flat().concat(T),q=ps.map(BigInt),f=ps.map(factor),R=seed.reduce((a,p)=>a*BigInt(p[0]),1n),S=seed.reduce((a,p)=>a*BigInt(p[1]),1n),Q=R*S*BigInt(T),b=BigInt(seed.length),m=1<<ps.length,all=m-1,rm=seed.reduce((a,p,i)=>a|(1<<(2*i)),0),sm=seed.reduce((a,p,i)=>a|(1<<(2*i+1)),0),cap=sqrt(Q**3n/(b*b)-1n);
const axes=[];for(let h=0;h<m;h++){let U=[1n,0n],rows=[];for(let i=0;i<ps.length;i++){let [a,v]=f[i];if(h>>i&1)v=-v;U=mul(U,[a,v]);rows.push([mod(a*inv(v,q[i]),q[i]),q[i]])}let r=crt(rows);axes.push({U,r,x:r%2n===0n?r:r+Q})}
let candidates=[],tested=0,pins=0,eligible=[0,0],congruences=0;
for(let sc=0;sc<2;sc++){let M=sc?S:R,cm=sc?sm:rm,E=Q/M;for(let h=0;h<m;h++){let g=h^(all^cm);if(h>g)continue;let C=[1n,0n],D=[1n,0n];for(let i=0;i<ps.length;i++){let [a,v]=f[i];if(h>>i&1)v=-v;if(cm>>i&1)C=mul(C,[a,v]);else D=mul(D,[a,v])}
let [u,v]=C,[a,d]=D,ellmax=sqrt(M)/b+1n,found=false;
for(let ell=1n;ell<=ellmax&&!found;ell++)for(let sign of [1n,-1n]){if(found)break;
let target=E*ell*sign,wx=centered(target*inv(u,abs(v)),abs(v)),wy=(target-u*wx)/v;
let t0=(-v*wx+u*wy)/M,maxT=E/(b*sqrt(M))+2n,step=maxT>BigInt(sample)?maxT/BigInt(sample):1n;
for(let t=-maxT;t<=maxT&&!found;t+=step){let w=[wx+v*(t0+t),wy-u*(t0+t)],z=scale(w,M);if(norm(z)*b*b>Q*Q)continue;let clean=true;
for(let i=0;i<q.length;i++)if(M%q[i]!==0n){let p=q[i],root=mod(-f[i][0]*inv(f[i][1],p),p);if(mod(z[0]+root*z[1],p)===0n||mod(z[0]-root*z[1],p)===0n){clean=false;break}}
if(!clean)continue;
let [alpha,beta]=mul(conj(C),z);if(alpha!==M*target)throw Error("projection");
let H=-d*ell*sign*(1n-a*beta);if(H===0n)throw Error("zero H");pins++;
let j0=mod((a*inv(d,E)-d*beta)*inv(M,E),E),k0=mod(axes[h].r*inv(E,M),M);
for(let aj of divisors(H))for(let j of [aj,-aj]){tested++;if(mod(j,E)!==j0)continue;let k=H/j;if(mod(k,M)!==k0)continue;congruences++;
let x=a*alpha+d*beta+M*j+E*k,y=a*alpha-d*beta-M*j+E*k;if(mod(x-axes[h].x,2n*Q)!==0n||mod(y-axes[g].x,2n*Q)!==0n)continue;
if(abs(x)>cap||abs(y)>cap||abs(x+2n*Q*BigInt(L-1))>cap||abs(y+2n*Q*BigInt(L-1))>cap)continue;
let rh=sub([x,1n],mul(conj(axes[h].U),z)),rg=sub([y,1n],mul(conj(axes[g].U),z));if(norm(rh)!==norm(rg))throw Error("norm");
if(orbit(rh)===orbit(rg))continue;candidates.push({h,g,sc,M,E,C,D,z,x,y,rh,rg,j,k,alpha,beta,H});eligible[sc]++;found=true;break}
}
}}
}
let used=new Set(),pinUsed=new Set(),selected=[],B=[];
 // Alternate scales to reduce first-scale bias
candidates.sort((x,y)=>x.h-y.h||x.sc-y.sc);
for(let row of candidates){if(used.has(row.h)||used.has(row.g)||pinUsed.has(key(row.z)))continue;used.add(row.h);used.add(row.g);pinUsed.add(key(row.z));selected.push(row);axes[row.h].x=row.x;axes[row.g].x=row.y;B.push({z:row.z,sc:row.sc})}
if(!selected.length)return {seed,T,Q:String(Q),tested,pins,congruences,eligible,selected:[]};
const n=m*L;for(let sc=0;sc<2;sc++){let c=sc?S:R;for(let j=1n;B.filter(p=>p.sc===sc).length<n/2;j++){let z=[2n*c*j,0n];if(gcd(j,Q/c)!==1n||pinUsed.has(key(z)))continue;if(norm(z)*b*b>Q*Q)throw Error("fill cap");B.push({z,sc});pinUsed.add(key(z))}}
let A=[],control=[],shift=new Set(selected.map(r=>r.h));for(let h=0;h<m;h++)for(let j=0;j<L;j++){let x=axes[h].x+2n*Q*BigInt(j),xc=x;if(shift.has(h)){let k=x+2n*Q*BigInt(L);xc=abs(k)<=cap?k:x-2n*Q*BigInt(L)}A.push(mul(axes[h].U,[x,1n]));control.push(mul(axes[h].U,[xc,1n]))}
let bb=B.map(p=>scale(p.z,Q));
function palette(aa){let labels=new Map(),g=0n,rad=0n,pinned=0;if(new Set(aa.concat(bb).map(key)).size!==2*n)throw Error("disjoint");for(let p of aa.concat(bb))if(norm(p)>rad)rad=norm(p);for(let z of bb){let local=new Map();for(let a of aa){let d=norm(sub(a,z));if(d%Q)throw Error("normalize");d/=Q;g=gcd(g,d);labels.set(d,(labels.get(d)||0)+1);local.set(d,(local.get(d)||0)+1)}for(let v of local.values())if(v>1)pinned+=v*(v-1)/2}let hist={};for(let v of labels.values())hist[v]=(hist[v]||0)+1;if(g!==1n||rad*b*b>Q**4n)throw Error("gcd/cap");return {K:labels.size,gcd:String(g),radiusSquared:String(rad),pinnedPairs:pinned,hist}}
const out={seed,T,L,Q,n,tested,pins,congruences,eligible,selected,axes:axes.map(a=>({U:a.U,x:a.x})),B,constructed:palette(A),control:palette(control)};return JSON.parse(JSON.stringify(out,(_,v)=>typeof v==="bigint"?String(v):v))
}
return [101,109,113,137,149,157,173,181,193,197,229,233].map(t=>build([[5,13]],t,3,250))
}
console.log(JSON.stringify(divisorExperiment(),null,2));
