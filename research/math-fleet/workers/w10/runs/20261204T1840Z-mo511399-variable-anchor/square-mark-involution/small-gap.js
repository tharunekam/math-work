const j=(v)=>JSON.stringify(v,(_,a)=>typeof a==='bigint'?a.toString():a);
const abs=n=>n<0n?-n:n;
function gcd(a,b){while(b)[a,b]=[b,a%b];return abs(a)}
const lcm=(a,b)=>a/gcd(a,b)*b;
function q(n,d=1n){if(!d)throw Error('zero denom');if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]}
const Q=(n)=>q(BigInt(n)),add=(x,y)=>q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>q(x[0]*y[1],x[1]*y[0]),cmp=(x,y)=>{let d=sub(x,y)[0];return d<0n?-1:d>0n?1:0},sq=x=>mul(x,x);
function isqrt(n){if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}} 
const exact=n=>{if(n<0n)return null;let s=isqrt(n);return s*s===n?s:null};
function curve(x){return [1n,x[0]+x[1]+x[2],x[0]*x[1]+x[0]*x[2]+x[1]*x[2],x[0]*x[1]*x[2]]}
function val(p,t){let y=0n;for(let i=p.length-1;i>=0;i--)y=y*t+p[i];return y}
function V(p,t){let y=Q(0);for(let i=p.length-1;i>=0;i--)y=add(mul(y,t),Q(p[i]));return y}
const der=p=>p.slice(1).map((v,i)=>v*BigInt(i+1));
function divis(n){let r=[];for(let i=1n;i*i<=n;i++)if(n%i===0n){r.push(i);if(i*i!==n)r.push(n/i)}return r}
function radDiv(n){n=abs(n);if(!n)throw Error('equal slopes');let ds=[1n];for(let p=2n;p*p<=n;p+=p===2n?1n:2n)if(n%p===0n){while(n%p===0n)n/=p;ds.push(...ds.map(d=>d*p))}if(n>1n)ds.push(...ds.map(d=>d*n));return ds}
function fd(a,b){let k=a/b;return a%b && ((a<0n)!==(b<0n))?k-1n:k}
function cf(D,k,Umax){let h=isqrt(D),N=k*k,Z=[];if(h*h===D){for(let f of divis(N)){let e=N/f;if(e<=f||(e-f)%(2n*h)||((e+f)&1n))continue;let X=(e+f)/2n,Y=(e-f)/(2n*h);if(X<=Umax)Z.push([X,Y])}return Z}let vmax=isqrt((Umax*Umax-N)/D);for(let g of divis(k)){let M=N/(g*g),vm=vmax/g;if(vm<1n)continue;for(let t=0,m=Number(M),dd=Number(D%M);t<m;t++){if(m>=80000000)throw Error("residue envelope");if(t*t%m!==dd)continue;let z=BigInt(t);let P=-z,Q=M,pp=0n,pm=1n,qp=1n,qm=0n;while(true){let a=fd(P+h+(Q<0n?1n:0n),Q),p=a*pm+pp,q=a*qm+qp;if(q>vm)break;let u=M*p+z*q;if(u>0n&&u*g<=Umax&&u*u-D*q*q===M)Z.push([g*u,g*q]);P=a*Q-P;if((D-P*P)%Q)throw Error('integercf');Q=(D-P*P)/Q;if(!Q)throw Error('zero');[pp,pm]=[pm,p];[qp,qm]=[qm,q]}}}return Z}
function closeRows(Dmax,Amax){let rows=new Map(),coverage=[];for(let d=1n;d<=Dmax;d++){let norm=cf(d,3n,8n*Amax+5n),n=0;for(let [X,Y]of norm){if((X-5n)%8n||Y%4n)continue;let a=(X-5n)/8n,k=Y/4n,c=a-d;if(c<=0n||k%2n!==1n)continue;let b=(k*k-5n)/4n-a;if(b<=0n||b===a||b===c)continue;if((a+1n)*(4n*a+1n)!==d*k*k)throw Error('norm');let t=[a,b,c].sort((u,v)=>u<v?-1:1),key=t.join(',');if(!rows.has(key)){rows.set(key,{d,a,b,c,k});n++}}coverage.push({gap:d,normRecords:norm.length,positive:n})}return{rows:[...rows.values()],coverage}}
function radPrimes(n){n=abs(n);if(!n)throw Error('repeat');let f=[];for(let p=2n;p*p<=n;p+=p===2n?1n:2n)if(n%p===0n){f.push(p);while(n%p===0n)n/=p}if(n>1n)f.push(n);return f}
function gapCurve(row,T){let [u,v,w]=[row.c,row.a,row.b],p=[...new Set([...radPrimes(w-u),...radPrimes(w-v)])],ds=[1n];for(let d of p)ds.push(...ds.map(x=>x*d));let hits=new Map(),norms=0;for(let d of ds){let Z=cf(u*v*d,v-u,2n*u*v*T+u+v);norms+=Z.length;for(let [X,Y]of Z){if((X-u-v)%(2n*u*v))continue;let t=(X-u-v)/(2n*u*v);if(t<=0n||t>T||(1n+w*t)%d||exact((1n+w*t)/d)===null)continue;let y=exact((1n+u*t)*(1n+v*t)*(1n+w*t));if(y===null)throw Error('square');hits.set(String(t),y)}}return{...row,primes:p,classes:ds.length,norms,hits:[...hits].sort((x,y)=>BigInt(x[0])<BigInt(y[0])?-1:1)}}
function closeMain(){let R=closeRows(64n,10n**6n),checks=R.rows.map(v=>gapCurve(v,10n**100n));if(checks.length!==21||checks.some(v=>j(v.hits.map(x=>x[0]))!==j(['1','4'])))throw Error('scope');return{coverage:R.coverage,checks}}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(j(closeMain())+'\n')
