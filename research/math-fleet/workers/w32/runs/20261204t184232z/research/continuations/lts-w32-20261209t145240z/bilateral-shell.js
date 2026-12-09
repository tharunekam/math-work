// Bilateral shell with exact Proth primes. Research-only.
function shellExperiment(){
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],sc=(k,[x,y])=>[k*x,k*y],conj=([x,y])=>[x,-y],norm=([x,y])=>x*x+y*y,key=z=>z.join(","),abs=x=>x<0n?-x:x,cmp=(a,b)=>a<b?-1:a>b?1:0;
const max=a=>a.reduce((a,b)=>a>b?a:b,0n),prod=a=>a.reduce((a,b)=>a*b,1n),gm=a=>a.reduce(mul,[1n,0n]);function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function pow(a,e,m){let r=1n;while(e){if(e&1n)r=r*a%m;a=a*a%m;e>>=1n}return r}
function proth(m){let two=1n<<BigInt(m);for(let k=1n;k<50000n;k+=2n){let p=k*two+1n;for(let a=2n;a<16n;a++){if(pow(a,(p-1n)/2n,p)===p-1n){let r=pow(a,(p-1n)/4n,p),x=p,y=r;while(y*y>p)[x,y]=[y,x%y];let t=p-y*y,lo=0n,hi=y+1n;while(hi*hi<=t)hi*=2n;while(hi-lo>1n){let z=(hi+lo)/2n;if(z*z<=t)lo=z;else hi=z}if(y*y+lo*lo!==p)throw Error("Cornacchia");return {p,k,m,a,g:[y,lo]}}}}throw Error("no Proth witness")}
const S=5n*101n,P=13n*109n,L=17n*113n,g=mul([1n,2n],[1n,10n]),M=2n*S*P*L,base=[L-2n*P,0n],out=[];
for(let k=2;k<=6;k++){
const factors=Array.from({length:k},(_,j)=>[1n+M*(1n<<BigInt(2*j)),M]),W=factors.reduce((zs,f)=>zs.flatMap(z=>[mul(z,f),mul(z,conj(f))]),[base]);
if(new Set(W.map(key)).size!==2**k||new Set(W.map(z=>String(norm(z)))).size!==1)throw Error("shell");
const w=W[0],a0=[2n*P,0n],A=W.map(z=>mul(g,add(a0,sub(w,z)))),B=W.map(z=>mul(g,add(a0,z))),r=max(A.concat(B).map(norm)),bits=r.toString(2).length;
const c1=proth(bits+2),c2=proth(bits+12),ps=[5n,13n,17n,c1.p,101n,109n,113n,c2.p],gs=[[1n,2n],[2n,3n],[1n,4n],c1.g,[1n,10n],[3n,10n],[7n,8n],c2.g],Q=prod(ps),count=W.length;
const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
const E=(c,t)=>t===0?(c===0?[1,5]:[2,6]):[],div=(z,i,cc)=>mul(z,cc?gs[i]:conj(gs[i])).every(x=>x%ps[i]===0n);
function valid(z,c,t,erase){return norm(z)>0n&&4n*norm(z)<Q&&abs(z[0]+z[1])%2n===BigInt(c)&&ps.every((_,i)=>div(z,i,false)===full(c,t,i)&&div(z,i,true)===erase.includes(i))}
const pools=[0,1].map(c=>[0,1,2,3].map(t=>{let h=gm(gs.filter((_,i)=>full(c,t,i))),p=[];for(let x=-12;x<=12;x++)for(let y=-12;y<=12;y++){let z=mul(h,[BigInt(x),BigInt(y)]);if(valid(z,c,t,[]))p.push(z)}return p.sort((a,b)=>cmp(norm(a),norm(b))||key(a).localeCompare(key(b))).slice(0,count)}));
const control=pools,actual=control.map(c=>c.map(a=>a.slice()));actual[0][0]=A;actual[1][0]=B;
function evalFull(X,erased){
let pts=X.map(c=>c.flat()),n=pts[0].length,K=new Set(),pins=pts.map(c=>c.map(()=>new Set())),hist=new Map(),G=0n,R=max(pts.flat().map(norm));
if(n!==4*count||pts[1].length!==n||new Set(pts.flat().map(key)).size!==2*n)throw Error("size");
for(let c=0;c<2;c++)for(let t=0;t<4;t++)for(let z of X[c][t])if(!valid(z,c,t,erased?E(c,t):[]))throw Error("type");
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let z=norm(sub(pts[0][i],pts[1][j])),t=Math.floor(i/count),s=Math.floor(j/count);if(z%ps[2*(t>>1)+(s>>1)]||z%ps[4+2*(t&1)+(s&1)])throw Error("coverage");K.add(z);G=gcd(G,z);pins[0][i].add(z);pins[1][j].add(z);hist.set(z,(hist.get(z)||0)+1)}
let shellK=new Set(),shellPins=[X[0][0].map(()=>new Set()),X[1][0].map(()=>new Set())],fiber=0;
for(let i=0;i<count;i++)for(let j=0;j<count;j++){let z=norm(sub(X[0][0][i],X[1][0][j]));shellK.add(z);shellPins[0][i].add(z);shellPins[1][j].add(z)}
const label=S*norm(w);if(erased){if(shellPins[0][0].size!==1||shellPins[1][0].size!==1||!shellPins[0][0].has(label)||!shellPins[1][0].has(label))throw Error("two shells");fiber=hist.get(label)}
return {n,K:K.size,G,R,shellK:shellK.size,shellPinSizes:shellPins.map(c=>c.map(s=>s.size)),fullPinSizes:pins.map(c=>c.map(s=>s.size)),specialLabel:erased?label:null,specialMultiplicity:fiber,maxFiber:Math.max(...hist.values())};
}
out.push({k,ps,gs,Q,certs:[c1,c2],factors,base,W,control,actual,baseline:evalFull(control,false),final:evalFull(actual,true)});
}
return out;
}

console.log(JSON.stringify(shellExperiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
