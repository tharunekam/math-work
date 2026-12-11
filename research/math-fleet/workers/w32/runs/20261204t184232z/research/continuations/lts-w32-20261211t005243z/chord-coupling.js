function experiment(){
const abs=x=>x<0n?-x:x, mod=(x,p)=>(x%p+p)%p, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}, mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b, sub=([a,b],[c,d])=>[a-c,b-d], scale=([a,b],k)=>[a*k,b*k], key=p=>p.join(","), assert=(c,m)=>{if(!c)throw Error(m)};
function prime(p){if(p<2n)return false;for(let i=2n;i*i<=p;i++)if(p%i===0n)return false;return true}
function split(p){assert(p%4n===1n&&prime(p),"split prime");for(let b=1n;b*b<p;b++)for(let a=b;a*a+b*b<=p;a++)if(a*a+b*b===p)return [a,b];throw Error("factor")}
function inv(a,p){let r=p,s=mod(a,p),u=0n,v=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}assert(r===1n,"inverse");return mod(u,p)}
function root([a,b],p){return mod(-a*inv(b,p),p)}
function crt(rows){let x=0n,P=1n;for(let [a,p] of rows){x+=P*mod((a-x)*inv(P,p),p);P*=p}return x}
function one(seed,L){
let R=seed.map(x=>BigInt(x[0])).reduce((a,b)=>a*b,1n),S=seed.map(x=>BigInt(x[1])).reduce((a,b)=>a*b,1n);
const ell=BigInt(L),b=BigInt(seed.length),minimum=400n*ell*ell*b*b*S/R+1n;
let T=minimum;for(const p of seed.flat())if(T<=BigInt(p))T=BigInt(p)+1n;while(T%4n!==1n||!prime(T))T++;
const ps=seed.flat().map(BigInt).concat(T),factors=ps.map(split),M=R*S*T,Q=5n*M,groups=1<<ps.length;
assert(ps.every(p=>p>10n*ell),"large non-special primes");
let A=[],B=[],control=[],witnesses=[],quotientChecks=0,nonconjugate=0;
for(let mask=0;mask<groups;mask++){
let C=[1n,0n],rows=[];
for(let i=0;i<ps.length;i++){let f=factors[i];if(mask>>i&1)f=[f[0],-f[1]];C=mul(C,f);rows.push([mod(-root(f,ps[i]),ps[i]),ps[i]])}
const U=mul(C,[2n,1n]),V=mul(C,[2n,-1n]),d=sub(U,V),c=(mask>>(ps.length-1)&1)?S:R;
assert(norm(d)===4n*M,"chord norm");
const rg=crt(rows.concat([[3n,5n]])),rh=crt(rows.concat([[2n,5n]]));
let k0=1n;while(mod(4n*M*c*k0-(rh-rg),5n)!==0n)k0++;
assert(k0<5n,"nonzero residue");
const xg=rg%2n===0n?rg+2n*Q:rg+Q;
const tbase=c*(k0+5n*(ell-1n)),xh=xg+tbase*4n*M,step=4n*c*Q;
assert(mod(xh,Q)===rh&&mod(xg,Q)===rg,"scalar residues");
const ai=A.length,bi=B.length;
for(let j=0;j<L;j++){A.push(mul(U,[xh+step*BigInt(j),1n]));control.push(mul(U,[xh+step*BigInt(j)+2n*Q,1n]))}
for(let j=0;j<L;j++){A.push(mul(V,[xg+step*BigInt(j),1n]));control.push(A[A.length-1])}
for(let j=0;j<2*L;j++){
const z=scale(d,c*(k0+5n*BigInt(j)));B.push(scale(z,Q));
for(const p of [5n,...ps]){assert((z[0]%p===0n&&z[1]%p===0n)===(c%p===0n),"exact rational quotient support");quotientChecks++}
}
for(let j=0;j<L;j++)for(let k=0;k<L;k++){let target=bi+L-1+j-k;witnesses.push([ai+j,ai+L+k,target]);assert(norm(sub(A[ai+j],B[target]))===norm(sub(A[ai+L+k],B[target])),"actual chord equality");nonconjugate++}
}
function palette(A,B){const n=A.length,all=new Set(A.concat(B).map(key));assert(all.size===2*n&&B.length===n,"balanced disjoint");let labels=new Set(),g=0n,radius2=0n;for(let a of A.concat(B)){let v=norm(a);if(v>radius2)radius2=v}
for(let a of A)for(let b of B){let v=norm(sub(a,b));assert(v>0n&&v%Q===0n,"integer normalized positive");v/=Q;g=gcd(g,v);labels.add(v)}
return {K:labels.size,gcd:String(g),rawRadiusSquared:String(radius2),subperiod:radius2<Q**4n,oneOverB:radius2*b*b<=Q**4n}}
const result=palette(A,B),base=palette(control,B);
assert(result.gcd==="1"&&base.gcd==="1","primitive");assert(result.oneOverB&&base.oneOverB,"radius bound");
let localLabels=new Set(),controlSurvivors=0;
for(const [i,j,k] of witnesses){localLabels.add(norm(sub(A[i],B[k]))/Q);if(norm(sub(control[i],B[k]))===norm(sub(control[j],B[k])))controlSurvivors++}
return {seed,L,T:String(T),Q:String(Q),n:A.length,constructed:result,control:base,witnesses:nonconjugate,distinctWitnessLabels:localLabels.size,controlSurvivors,quotientChecks,mixedEdges:2*A.length*B.length};
}
return [[[37,41]],[[37,41],[101,109]],[[37,41],[101,109],[1009,1013]]].flatMap(seed=>[2,3].map(L=>one(seed,L)));
}
console.log(JSON.stringify(experiment(),null,2));
