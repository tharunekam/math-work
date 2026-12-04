function denominators(H=1500){
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return Math.abs(a)},factor=n=>{let a=[];for(let p=2;p*p<=n;p+=(p===2?1:2))if(n%p===0){let e=0;while(n%p===0){n/=p;e++}a.push([p,e])}if(n>1)a.push([n,1]);return a};
const mod=(x,p)=>(x%p+p)%p;
function signature(D,points){let k0=432n*BigInt(D)**2n,rows=[],masks=Array(points.length).fill(0n);for(let p=7;p<=500;p+=2){if(p%3!==1||D%p===0||Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(i=>p%i===0))continue;let k=Number(k0%BigInt(p)),roots=Array.from({length:p},(_,i)=>i).filter(x=>x*x*x%p===k);if(roots.length!==3)continue;let sq=new Set(Array.from({length:p},(_,y)=>y*y%p)),inv=x=>{x=mod(x,p);for(let j=1;j<p;j++)if(x*j%p===1)return j;throw Error("inverse")};
if(points.some(q=>q[2]%p===0))continue;let sig=points.map(([a,b,c])=>{let S=BigInt(a)**2n+BigInt(a)*BigInt(b)+BigInt(b)**2n,x=mod(Number(12n*S%BigInt(p))*inv(c*c%p),p);return roots.reduce((t,e,j)=>{let f=mod(x-e,p);if(!f)f=roots.filter(z=>z!==e).reduce((r,z)=>mod(r*(e-z),p),1);return t|(!sq.has(f)?1<<j:0)},0)});masks=masks.map((x,i)=>(x<<3n)|BigInt(sig[i]));rows.push({p,roots,sig})}
let basis=[],pivot=new Map();for(let i=0;i<masks.length;i++){let x=masks[i];while(x){let b=x.toString(2).length-1;if(pivot.has(b))x^=pivot.get(b);else{pivot.set(b,x);basis.push(i);break}}}return {rank:basis.length,basis,rows}}
let results=[];for(let D of [152551,845208]){let df=factor(D),points=[],checks=0,primitive=0;
for(let c=1;c<=H;c++){let f=new Map(df);for(let [p,e] of factor(c))f.set(p,(f.get(p)||0)+3*e);let N=BigInt(D)*BigInt(c)**3n,lim=Math.floor(Math.cbrt(D)*c)+1;let ds=[1];for(let [p,e] of f){let prev=ds.slice(),q=1;for(let j=1;j<=e;j++){q*=p;if(q>lim)break;for(let v of prev)if(v*q<=lim)ds.push(v*q)}}for(let h of ds){let a=BigInt(h);if(a*a*a>=N)continue;checks++;let z=4n*N/a-a*a;if(z%3n)continue;z/=3n;let s=BigInt(Math.floor(Math.sqrt(Number(z))));while(s*s>z)s--;while((s+1n)**2n<=z)s++;if(s*s!==z||s<=a||(s+a)%2n)continue;let u=(s+a)/2n,v=(s-a)/2n;if(u**3n-v**3n!==N)throw Error("equation");let x=Number(u),y=Number(v);if(!Number.isSafeInteger(x)||!Number.isSafeInteger(y))throw Error("range");if(gcd(gcd(x,y),c)!==1)continue;primitive++;points.push([x,y,c])}}
let sig=signature(D,points);results.push({D,H,factorization:df,checks,primitive,points,signature:sig})}
return results;
}
console.log(JSON.stringify(denominators(),null,2));
