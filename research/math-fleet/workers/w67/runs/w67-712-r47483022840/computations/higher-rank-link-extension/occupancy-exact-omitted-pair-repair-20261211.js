function replay(){
const choose=(n,k)=>{if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v};
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const rat=(a,b=1n)=>{let d=gcd(a,b);return [a/d,b/d]};
const add=(a,b)=>rat(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
const neg=a=>[-a[0],a[1]];
const show=a=>a.map(String);
const floor30=a=>(a[0]*10n**30n/a[1]).toString();
const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
function integral(poly){let v=[0n,1n];for(const [u,a] of poly)if(a)v=add(v,rat(a,BigInt(u+1)));return v}
function mass(q,r){let v=1n;for(let i=0;i<r;i++)v*=BigInt(q-i);return rat(v,BigInt(q)**BigInt(r))}
function triple(k,r){let q=k+2,n=Number(choose(k,r))-1,h=Number(choose(k-1,r))-1,L=Number(choose(q-r,2));let poly=new Map();function put(e,a){poly.set(e,(poly.get(e)||0n)+a)}for(let j=0;j<=L-3;j++){let a=choose(L-3,j)*(j%2?-1n:1n);for(const [e,c] of [[0,1n],[n,-3n],[2*n-h,3n],[3*n-2*h,-1n]])put(j*n+e,a*c)}return mul(mass(q,r),integral(poly))}
let checked=0,rows=[];
for(let r=3;r<=8;r++)for(let g=1;g<=4;g++){
let k=r+g,q=k+2,m=g+2,edges=[];for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)edges.push((1<<i)|(1<<j));
let L=edges.length,B=1<<L,all=B-1,z=new Uint32Array(B);
let total=Number(choose(q,r));if(total>=2**32)throw Error("integer overflow");
for(let T=0;T<(1<<m);T++){let sig=0;for(let j=0;j<L;j++)if(!(edges[j]&T))sig|=1<<j;z[sig]+=Number(choose(r,pc(T)))}
for(let i=0;i<L;i++)for(let mask=0;mask<B;mask++)if(mask&(1<<i))z[mask]+=z[mask^(1<<i)];
if(z[all]!==total)throw Error("mass");
let poly=new Map([[0,1n]]);
for(let F=1;F<B;F++){let U=total-z[all^F];if(U<1)throw Error("union");let e=U-1;poly.set(e,(poly.get(e)||0n)+(pc(F)%2?-1n:1n));if(r<=4&&g<=3){let u=0;for(let D=0;D<(1<<q);D++)if(pc(D)===r){let T=D>>r;for(let j=0;j<L;j++)if((F&(1<<j))&&!(edges[j]&T)){u++;break}}if(u!==U)throw Error("physical union");checked++}}
let exact=mul(mass(q,r),integral(poly)),base=triple(k,r),delta=add(exact,neg(base));if(delta[0]<0n)throw Error("Harris");
rows.push({k,r,q,L,parentSubsets:B-1,exact:show(exact),triple:show(base),gain:show(delta),lower30:floor30(exact)})
}
return {checked,rows,totalSubsets:rows.reduce((a,b)=>a+b.parentSubsets,0),strict:rows.filter(x=>x.gain[0]!=="0").length}
}
console.log(JSON.stringify(replay(),null,2));
