function replayCentral(data){
const N=([x,y])=>x*x+y*y,sub=([x,y],[a,b])=>[x-a,y-b],mod=(x,m)=>(x%m+m)%m;
function val(a,p){if(a===0n)return Infinity;let e=0;while(a%p===0n){e++;a/=p}return e}
function gcd(a,b){while(b){let q=a%b;a=b;b=q}return a}
function gauss(p){for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b)&&a<b)return [BigInt(b),BigInt(a)]}throw Error("gauss")}
function local(p,k,j){let [a,b]=gauss(p),x=1n,y=0n;for(let l=0;l<k;l++){let c=l<j?b:-b;[x,y]=[a*x-c*y,c*x+a*y]}return [[x,y],[-y,x],[-x,-y],[y,-x]]}
function ip(p,bound){let r=1n;while((r*r+1n)%p!==0n)r++;let q=p;while(q<=bound){let k=0n;for(;k<p;k++)if((r*r+1n+2n*r*k*q)%(q*p)===0n)break;if(k===p)throw Error("lift");r+=k*q;q*=p}return [r,q]}
let fields=0,edges=0,localChecks=0,sameResidue=0,orbitRows=0,sharpChecks=0,collisionPairs=0;
function inspect(A,B,r,ps,ks){
let M=BigInt(r.M),maxR=0n;for(let a of [...A,...B])if(N(a)>maxR)maxR=N(a);
let roots=ps.map(p=>ip(BigInt(p),4n*maxR+1n)),mapB=B.map(()=>new Map),K=new Set,g=0n,minA=A.length,minB=B.length,maxFiber=1,coll=0;
function certify(a,targets,L){maxFiber=Math.max(maxFiber,targets.length);for(let i=0;i<targets.length;i++)for(let j=0;j<i;j++){coll++;let b=targets[i],c=targets[j],D=N(sub(b,c));if(D%2n)throw Error("parity");for(let h=0;h<ps.length;h++){
let p=BigInt(ps[h]),[rho,q]=roots[h],split=([x,y])=>[mod(x+rho*y,q),mod(x-rho*y,q)],u=split(sub(b,a)),v=split(sub(c,a)),t=val(u[0],p),w=val(u[1],p),t2=val(v[0],p),l=val(L,p),e=val(D,p);
if(t+w!==l||e!==l+2*val(mod(u[0]-v[0],q),p)-t-t2)throw Error("exact valuation identity");
let m=p**BigInt(ks[h]);if(mod(b[0]-c[0],m)===0n&&mod(b[1]-c[1],m)===0n){let bound=Math.min(t,w)<ks[h]?2*ks[h]+Math.abs(t-w):2*ks[h];if(e<bound)throw Error("central bound");sameResidue++}localChecks++}}}
for(let a of A){let mapA=new Map;for(let j=0;j<B.length;j++){let b=B[j],L=N(sub(a,b));if(L%M)throw Error("M");g=gcd(g,L);K.add(L);let fa=mapA.get(L)||[];fa.push(b);mapA.set(L,fa);let fb=mapB[j].get(L)||[];fb.push(a);mapB[j].set(L,fb)}minA=Math.min(minA,mapA.size);for(let [L,fs] of mapA)certify(a,fs,L)}
for(let j=0;j<B.length;j++){minB=Math.min(minB,mapB[j].size);for(let [L,fs] of mapB[j])certify(B[j],fs,L)}
let s={n:A.length,K:K.size,minA,minB,maxFiber,coll,sub:maxR<M*M,gcdOverM:String(g/M),maxR2:String(maxR)};
for(let k of Object.keys(s)){if(s[k]!==r[k])throw Error("field "+k);fields++}edges+=A.length*B.length;collisionPairs+=coll;return K.size}
for(let r of data.rows){let {ps,k,js}=r,M=BigInt(r.M);let A=[],B=[];for(let side of [0,1]){let idx=ps.map((p,i)=>i).filter(i=>i%2===side),opts=idx.map(i=>js.flatMap(j=>local(ps[i],k,j)).map(z=>z.map(x=>x*M/(BigInt(ps[i])**BigInt(k))))),len=opts.reduce((a,b)=>a*b.length,1);for(let m=0;m<len;m++){let n=m,z=[0n,0n];for(let v of opts){let [x,y]=v[n%v.length];z[0]+=x;z[1]+=y;n=Math.floor(n/v.length)}(side?B:A).push(z)}}
let K=inspect(A,B,r,ps,ps.map(()=>k));let f=(A.filter(z=>z[1]===0n).length*B.filter(z=>z[1]===0n).length)+(A.filter(z=>z[0]===0n).length*B.filter(z=>z[0]===0n).length);
if([...A,...B].some(([x,y])=>x===y||x===-y))throw Error("diagonal");if(K!==(A.length*B.length+f)/8)throw Error("orbit");orbitRows++}
for(let r of data.sharp){let A=r.A.map(z=>z.map(BigInt)),B=r.B.map(z=>z.map(BigInt)),ps=r.spec.map(x=>x[0]),ks=r.spec.map(x=>x[1]);inspect(A,B,r,ps,ks);let d=N(sub(B[0],B[1]));if(String(d)!==r.expected||N(B[0])!==N(B[1]))throw Error("sharp");for(let {p,e,bound} of r.local){if(val(d,BigInt(p))!==e||e!==bound)throw Error("sharp local");sharpChecks++}}
return {fields,edges,localChecks,sameResidue,orbitRows,sharpChecks,collisionPairs}
}
console.log(JSON.stringify(replayCentral(require('./central-fan-results.json')),null,2));
