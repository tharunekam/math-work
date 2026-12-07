// Node.js 18+, integer-only independent audit of the fourteen unresolved fixed sums.
function neutralFixed(n,jn) {
 const j=BigInt(jn),N=24n*BigInt(n),K=N-2n*j**3n+2n*j,a=-36n*j*j,b=216n*j**3n*K;
 if(!j)throw Error("nonzero j required");
 const factors=new Map();
 function addFactor(u,e) {for(let p=2;p*p<=u;p+=p===2?1:2){while(u%p===0){factors.set(p,(factors.get(p)||0)+e);u/=p;}}if(u>1)factors.set(u,(factors.get(u)||0)+e);}
 const nDis=27n*K*K-4n;const core=nDis<0n?-nDis:nDis;
 if(core>BigInt(Number.MAX_SAFE_INTEGER))throw Error("input exceeds trial-factor range");
 addFactor(46656,1);addFactor(Math.abs(jn),6);addFactor(Number(core),1);
 const divisors=[1n];
 for(const [p,v]of factors){const len=divisors.length;let pow=1n;for(let e=1;e<=v;e++){pow*=BigInt(p);for(let i=0;i<len;i++)divisors.push(divisors[i]*pow);}}
 const h=12n*(j<0n?-j:j)+2n,disc=46656n*j**6n*core;
 let recombined=1n;for(const [p,v]of factors)recombined*=BigInt(p)**BigInt(v);if(recombined!==disc)throw Error("factorization");
 const xTiny=new Map();const F=x=>x*x*x+a*x;
 for(let x=-h;x<=h;x++){const k=F(x);if(!xTiny.has(k))xTiny.set(k,[]);xTiny.get(k).push(x);}
 function cubert(v){if(v<2n)return v;let x=1n<<BigInt(Math.ceil(v.toString(2).length/3));while(true){const y=(2n*x+v/(x*x))/3n;if(y>=x)return x;x=y;}}
 let integralHalves=0,slopeIntegral=0;const Xs=new Set(),sol=new Map();
 for(const y of divisors){const t=y*y-b,sign=t<0n?-1n:1n,R=sign*t;
 const roots=[...(xTiny.get(t)||[])];let g=cubert(R),X=0n;
 if(g> -a){if(F(g+1n)===R)X=g+1n;}
 else {let lo=g>h?g:h+1n,hi=g+h+2n;while(lo<=hi){const mid=(lo+hi)/2n,v=F(mid);if(v<R)lo=mid+1n;else if(v>R)hi=mid-1n;else {X=mid;break;}}}
 if(X>h)roots.push(sign*X);
 for(const x of roots){if(F(x)+b!==y*y)throw Error("cubic root");integralHalves++;
 const m=3n*x*x+a;if(m%(2n*y))continue;const slope=m/(2n*y),X=slope*slope-2n*x,Y=slope*(x-X)-y;
 if(Y*Y!==F(X)+b)throw Error("duplication");slopeIntegral++;Xs.add(X.toString());
 if(X%(6n*j)||Y%(36n*j*j))continue;
 const z=-X/(6n*j),r=Y/(36n*j*j);if(z%2n===0n||(j+r)%2n===0n)continue;
 const triple=[(j+r-1n)/2n,(j-r-1n)/2n,(z-1n)/2n];
 const pyr=u=>u*(u+1n)*(2n*u+1n)/6n;if(triple.reduce((v,t)=>v+pyr(t),0n)!==BigInt(n))throw Error("witness");
 sol.set(triple.map(String).join(","),triple.map(String));
 }}
 return {n,j:jn,discriminant:disc.toString(),divisors:divisors.length,integralHalves,slopeIntegral,integralDoubleX:[...Xs].sort(),solutions:[...sol.values()]};
}

const controls=[[1,2,['-23','25']],[6,4,['-47','49']]];
for(const [n,j,x] of controls){const got=neutralFixed(n,j);if(JSON.stringify(got.integralDoubleX)!==JSON.stringify(x))throw Error('failed integral double control');}
const targets=[-64,-54,-43,-29,-27,-24,-6,6,18,19,24,38,43,54];
const rows=targets.map(j=>neutralFixed(8782,j));
console.log(JSON.stringify({target:8782,distinctFibers:rows.length,totalDivisors:rows.reduce((s,r)=>s+r.divisors,0),rows},null,2));
