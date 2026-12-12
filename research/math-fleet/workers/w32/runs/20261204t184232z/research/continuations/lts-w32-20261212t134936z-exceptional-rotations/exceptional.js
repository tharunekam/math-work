function experiment() {
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b, add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d];
const key=z=>z.join(","),scale=(z,k)=>z.map(x=>k*x);
const isqrt=n=>{if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y;}};
const sqfree=n=>{if(n<=1n||n%2n===0n)return false;for(let p=3n;p*p<=n;p+=2n){if(n%p===0n){n/=p;if(n%p===0n||p%4n!==1n)return false;}}return n===1n||n%4n===1n;};
const LCM=W=>W.reduce((s,b)=>s/gcd(s,norm(b))*norm(b),1n);
const primes=[[1n,2n],[3n,2n],[1n,4n],[5n,2n],[1n,6n],[5n,4n],[7n,2n],[5n,6n]];
function seed(h,limit){let a=[1n,0n],W=[[1n,0n]];for(const z of primes.slice(0,h)){a=mul(a,z);W=W.flatMap(w=>[mul(w,z),mul(w,conj(z))]);}a=a.map(abs);let out=[a],seen=new Set([String(norm(a))]);for(const w of W){let u=mul([1n,1n],w);for(let j=0;j<4;j++,u=mul(u,[0n,1n])){let b=add(a,u),q=norm(b);if(b[0]<=0n||b[1]===0n||seen.has(String(q))||!sqfree(q))continue;seen.add(String(q));out.push(b);}}return out.slice(0,limit);}
function coefficients(B){let M=LCM(B),Z=B.map(b=>scale(conj(b),M/norm(b))),F=[];for(let i=0;i<Z.length;i++)for(let j=i;j<Z.length;j++){F.push({i,j,A:norm(Z[i])+norm(Z[j]),C:mul(Z[i],Z[j])});}return {M,Z,F};}
function evalMixed(F,g){const G=norm(g),g2=mul(g,g),labels=new Map();for(const f of F){let l=f.A*G+2n*(g2[0]*f.C[0]+g2[1]*f.C[1]);let a=labels.get(l)||[];a.push([f.i,f.j]);labels.set(l,a);}return labels;}
function palette(B,g,coef){const W=B.flatMap(b=>[mul(g,b),conj(mul(g,b))]), M=LCM(W),P=W.map(b=>scale(conj(b),M/norm(b)));if(new Set(P.map(key)).size!==P.length||P.some(p=>P.some(q=>p[0]===-q[0]&&p[1]===-q[1])))throw Error("not disjoint");let labels=new Set(),within=new Set(),cross=new Set(),gg=0n,maxN=0n,minPin=Infinity,maxFiber=0, edges=0;
for(let i=0;i<P.length;i++){let pin=new Map();if(norm(P[i])>maxN)maxN=norm(P[i]);for(let j=0;j<P.length;j++){let l=norm(add(P[i],P[j]));if(l===0n)throw Error("zero");labels.add(l);(i%2===j%2?within:cross).add(l);gg=gcd(gg,l);pin.set(l,(pin.get(l)||0)+1);edges++;}minPin=Math.min(minPin,pin.size);maxFiber=Math.max(maxFiber,...pin.values());}
let F=coef.F, ec=evalMixed(F,g);if(ec.size!==cross.size||labels.size!==within.size+cross.size)throw Error("cross formula/active separation");
let locks=0,samePinLocks=0;for(const group of ec.values())for(let a=0;a<group.length;a++)for(let b=a+1;b<group.length;b++){let [i,j]=group[a],[k,l]=group[b];let d=sub(mul(B[i],B[j]),mul(B[k],B[l]));let z=mul(d,conj(g)),G=norm(g);if(z.some(x=>x%G))throw Error("product lock");locks++;for(const u of [i,j])if(u===k||u===l){let v=u===i?j:i,w=u===k?l:k;let dd=mul(sub(B[v],B[w]),conj(g));if(dd.some(x=>x%G))throw Error("pin lock");samePinLocks++;break;}}
return {gamma:g.map(String),G:String(norm(g)),n:P.length,K:labels.size,within:within.size,cross:cross.size,minimumPin:minPin,maxFiber,gcd:String(gg),normalizedRadius2Ratio:String(maxN/gcd(maxN,M*M*gg))+"/"+String(M*M*gg/gcd(maxN,M*M*gg)),locks,samePinLocks,edges};
}
function candidates(B,coef){let {M,F}=coef;let all=new Map(),irrational=0,rational=0,large=0,noncoprime=0,nonSquarefree=0,degenerate=0,unit=0,tests=0;
function push(u,v){if(u===0n&&v===0n)return;let d=gcd(u,v);u/=d;v/=d;if(u<0n||(u===0n&&v<0n)){u=-u;v=-v;}let G=u*u+v*v;if(G===1n){unit++;return;}if(G>100000000n){large++;return;}if(gcd(G,M)!==1n){noncoprime++;return;}if(!sqfree(G)){nonSquarefree++;return;}all.set(key([u,v]),[u,v]);}
for(let i=0;i<F.length;i++)for(let j=i+1;j<F.length;j++){tests++;let A=F[i].A-F[j].A,[x,y]=sub(F[i].C,F[j].C);if(x===0n&&y===0n&&A===0n)throw Error("identical functions");let D=4n*(x*x+y*y)-A*A;if(D<0n){irrational++;continue;}let s=isqrt(D);if(s*s!==D){irrational++;continue;}rational++;let a=A-2n*x,b=4n*y,c=A+2n*x;if(a!==0n){push(a,-2n*y+s);push(a,-2n*y-s);}else{push(0n,1n);if(b!==0n)push(b,-c);else degenerate++;}}
return {all:[...all.values()],tests,irrational,rational,large,noncoprime,nonSquarefree,degenerate,unit};}
const inputs=[];for(let h=2;h<=6;h++){const B=seed(h,18);if(B.length>=3)inputs.push({name:"shell"+h,B});}
inputs.push({name:"prime-seed",B:primes});
inputs.push({name:"prime-seed-short",B:primes.slice(0,5)});
let rows=[],totalEdges=0,totalTests=0;for(const {name,B} of inputs){let coef=coefficients(B),r=candidates(B,coef),ranked=r.all.map(g=>({g,count:evalMixed(coef.F,g).size})).sort((a,b)=>a.count-b.count||Number(norm(a.g)-norm(b.g)));let best=ranked.slice(0,4),data=[];for(const {g} of best){let configurations=[];for(const h of [g,conj(g),mul(g,[0n,1n]),mul(conj(g),[0n,1n])]){let p=palette(B,h,coef);totalEdges+=p.edges;configurations.push(p);}data.push(configurations);}let ctrl=null;for(const g of [[2n,1n],[4n,1n],[6n,1n],[8n,3n],[10n,1n],[16n,1n],[20n,1n],[24n,1n],[26n,1n]])if(gcd(norm(g),coef.M)===1n&&sqfree(norm(g))&&evalMixed(coef.F,g).size===coef.F.length){ctrl=palette(B,g,coef);totalEdges+=ctrl.edges;break;}
totalTests+=r.tests;rows.push({name,B:B.map(b=>b.map(String)),m:B.length,functions:coef.F.length,candidates:r.all.length,tests:r.tests,rational:r.rational,large:r.large,noncoprime:r.noncoprime,nonSquarefree:r.nonSquarefree,unit:r.unit,degenerate:r.degenerate,selected:data,genericControl:ctrl});}
return {heightLimit:"100000000",rows,totalEdges,totalTests};
}
console.log(JSON.stringify(experiment(),null,2));
