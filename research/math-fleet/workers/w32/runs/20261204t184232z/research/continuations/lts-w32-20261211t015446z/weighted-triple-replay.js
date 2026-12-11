function weightedTripleReplay(){
const mod=(a,m)=>(a%m+m)%m,abs=x=>x<0n?-x:x,N=([a,b])=>a*a+b*b,mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],det=([a,b],[c,d])=>a*d-b*c,assert=(c,s)=>{if(!c)throw Error(s)};
function inv(a,m){for(let i=1n;i<m;i++)if(mod(a*i,m)===1n)return i;throw Error("inverse")}
function factor(p){for(let b=1;b*b<p;b++){let a=Math.floor(Math.sqrt(p-b*b));if(a*a+b*b===p&&a>=b)return [BigInt(a),BigInt(b)]}throw Error("factor")}
function test(ps,full){let q=ps.map(BigInt),f=ps.map(factor),Q=q.reduce((a,b)=>a*b,1n),m=1<<ps.length,all=m-1;function prod(h,mask){let u=[1n,0n];for(let i=0;i<f.length;i++)if(mask>>i&1)u=mul(u,h>>i&1?conj(f[i]):f[i]);return u}
function rational(mask){let a=1n;for(let i=0;i<q.length;i++)if(mask>>i&1)a*=q[i];return a}
let roots=f.map(([a,b],i)=>mod(-a*inv(b,q[i]),q[i])),A=[];for(let h=0;h<m;h++){let u=prod(h,all);A.push(q.map((p,i)=>{let t=h>>i&1?-roots[i]:roots[i];return {t,c:mod(2n*t*(u[0]-t*u[1]),p)}}))}
let tot={ps,Q:String(Q),pins:0,axisResidues:0,triples:0,matchingDivisorChecks:0,strictWeightChecks:0,goodAxisChecks:0,maxConditioned:0,maxActiveEligibleFiber:0,weightedFiveWordChecks:0};
function pin(z){let Z=0,O=0,U=0;for(let i=0;i<q.length;i++){let p=q[i],t=roots[i],a=mod(z[0]+t*z[1],p),b=mod(z[0]-t*z[1],p);if(a===0n&&b===0n)Z|=1<<i;else if(a===0n||b===0n)O|=1<<i;else U|=1<<i}
let Zprod=rational(Z),P=rational(O),H=rational(U),groups=new Map(),active=Array(m).fill(1n),good=0;
for(let h=0;h<m;h++){let vals=A[h].map(({t,c},i)=>mod(c*(z[0]+t*z[1]),q[i]));let k=vals.join(","),hs=groups.get(k)||[];hs.push(h);groups.set(k,hs);for(let i=0;i<q.length;i++)if((O>>i&1)&&vals[i]!==0n)active[h]*=q[i];if(active[h]**2n>=P)good++}
assert(good*2>=m,"complement half");tot.goodAxisChecks+=m;
for(let hs of groups.values()){let part={};for(let h of hs){assert((h&O)===(hs[0]&O)&&active[h]===active[hs[0]],"one-sided orientation");let k=h&Z;part[k]=(part[k]||0)+1;assert(part[k]<=2,"conditioned size");tot.maxConditioned=Math.max(tot.maxConditioned,part[k])}
let Pa=active[hs[0]];if(Pa**3n>=Zprod){assert(hs.length<=2,"active weight threshold");tot.maxActiveEligibleFiber=Math.max(tot.maxActiveEligibleFiber,hs.length)}
if(H*Pa**30n>=Zprod**3n&&hs.length>=5)throw Error("five-word strict weight");
if(hs.length>=5)tot.weightedFiveWordChecks++;
for(let i=0;i<hs.length;i++)for(let j=i+1;j<hs.length;j++)for(let k=j+1;k<hs.length;k++){let h=hs[i],g=hs[j],v=hs[k],B=(h^g)&(h^v),C=(g^h)&(g^v),D=(v^h)&(v^g),common=all^(B|C|D),maj=h^B,bc=prod(maj,B),cc=prod(maj,C),dc=prod(maj,D),A0=rational(common&U)*Pa,Zv=rational((B|C|D)&Z);for(let [mask,u,w] of [[B,cc,dc],[C,bc,dc],[D,bc,cc]]){let d=det(u,w),M=A0*rational(mask&U);assert(d!==0n&&d%M===0n&&d*d<N(u)*N(w)&&M*M<N(u)*N(w),"matching determinant strict bound");tot.matchingDivisorChecks++}assert(A0**3n<Zv,"strict triple weight");tot.triples++;tot.strictWeightChecks++}}
tot.pins++;tot.axisResidues+=m;
}
if(full){for(let x=0n;x<Q;x++)for(let y=0n;y<Q;y++)pin([x,y])}else{let state=987654321n;for(let zm=0;zm<=all;zm++){let M=rational(zm),E=Q/M;for(let j=0;j<120;j++){state=(6364136223846793005n*state+1442695040888963407n)%(1n<<64n);let x=state%E;state=(6364136223846793005n*state+1442695040888963407n)%(1n<<64n);let y=state%E;pin([M*x,M*y])}}}
return tot}
return [test([5,13],true),test([5,17],true),test([13,17],true),test([5,13,17],false),test([5,13,17,29],false),test([5,13,101,109],false),test([5,13,101,109,1009],false)]
}
console.log(JSON.stringify(weightedTripleReplay(),null,2));
