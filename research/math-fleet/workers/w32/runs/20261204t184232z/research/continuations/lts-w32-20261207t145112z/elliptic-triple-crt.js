function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}

function assert(x,msg){if(!x)throw Error(msg)}

function mod(a,b){return (a%b+b)%b}

function frac(a,b=1n){assert(b!==0n,"zero denom");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}

function add(a,b){return frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}

function neg(a){return [-a[0],a[1]]}

function sub(a,b){return add(a,neg(b))}

function mul(a,b){return frac(a[0]*b[0],a[1]*b[1])}

function div(a,b){return frac(a[0]*b[1],a[1]*b[0])}

function sq(a){return mul(a,a)}

function eq(a,b){return a[0]===b[0]&&a[1]===b[1]}

function ecAdd(P,Q){if(!P)return Q;if(!Q)return P;let [x,y]=P,[u,v]=Q;if(eq(x,u)&&eq(y,neg(v)))return null;let s=eq(x,u)?div(sub(mul(frac(3n),sq(x)),frac(576n)),mul(frac(2n),y)):div(sub(v,y),sub(u,x));let z=sub(sub(sq(s),x),u),w=sub(mul(s,sub(x,z)),y);assert(eq(sq(w),sub(mul(sq(z),z),mul(frac(576n),z))),"curve");return [z,w]}

function heights(k){let P=[frac(25n),frac(35n)],R=null;for(let j=0;j<k;j++)R=ecAdd(R,P);let [x,y]=R,Q=ecAdd(R,R),D=add(Q[0],frac(25n));let h=[-24n,0n,24n].map(e=>{let A=e===0n?-576n:1152n,z=div(sub(sq(sub(x,frac(e))),frac(A)),mul(frac(2n),y));if(z[0]<0n)z=neg(z);assert(eq(sq(z),sub(Q[0],frac(e))),"square");return z});let q=h[0][1];assert(h.every(v=>v[1]===q),"common q");return {q,h:[0n,...h.map(v=>v[0])],D}}

function powmod(a,b,p){let r=1n;while(b){if(b&1n)r=r*a%p;a=a*a%p;b>>=1n}return r}

function sqrtm1(p){for(let g=2n;g<p;g++)if(powmod(g,(p-1n)/2n,p)===p-1n){let a=powmod(g,(p-1n)/4n,p);assert(a*a%p===p-1n,"root -1");return a}throw Error("no root")}

function isprime(p){if(p<2||p%2===0)return p===2;for(let d=3;d*d<=p;d+=2)if(p%d===0)return false;return true}

function splitblock(start,count,q){let p=start+(1-start%4+4)%4,a=[];for(;p<2*start&&a.length<count;p+=4)if(isprime(p)&&q%BigInt(p)!==0n)a.push(BigInt(p));assert(a.length===count,"insufficient primes");return a}

function inv(a,p){return powmod(mod(a,p),p-2n,p)}

function crt(x,M,b,p){let t=mod((b-x)*inv(M,p),p);return [x+M*t,M*p]}

function labelsFor(j,l,X,x,h,q,r,ph){let a=new Map();for(let i=0;i<4;i++)for(let u=0;u<4;u++)for(let t=1-r;t<r;t++)if(Math.abs(t+ph[i]-ph[u])%2===1){let dx=BigInt(X[j]-X[l]+x[i]-x[u]),dy=h[i]-h[u]+q*BigInt(t),key=dx+","+dy;if(!a.has(key))a.set(key,{j,l,dx,dy,primes:[]})}return [...a.values()]}

function internal(q,h,r,x,ph){let S=new Set();for(let i=0;i<4;i++)for(let u=0;u<4;u++)for(let t=1-r;t<r;t++)if(Math.abs(t+ph[i]-ph[u])%2===1){let dx=q*BigInt(x[i]-x[u]),dy=h[i]-h[u]+q*BigInt(t);S.add(String(dx*dx+dy*dy))}return S}

function scope(k,r,P,B,start,extra){let {q,h,D}=heights(k),x=[0,1,5,7],ph=[0,1,1,1],X=Array.from({length:P},(_,j)=>20*2**j),I=internal(q,h,r,x,ph),labels=[],byJ=Array.from({length:P},()=>[]);for(let j=1;j<P;j++)for(let l=0;l<j;l++){let L=labelsFor(j,l,X,x,h,q,r,ph);assert(L.length===13*r-6,"label count");labels.push(...L);byJ[j].push(...L)}let blocks=[],C=1n,M=1n;for(let b=0;b<B;b++){let block=splitblock(start*10**b,labels.length+1+extra,q);C*=block[0];for(let p of block)M*=p;for(let i=1;i<block.length;i++)labels[(i-1)%labels.length].primes.push({b,p:block[i],root:sqrtm1(block[i])});blocks.push(block)}let H=[0n],liftCounts=[],palette=new Set([...I].map(z=>String(BigInt(z)*C*C)));for(let j=1;j<P;j++){let a=j===1?1n:0n,m=j===1?C:1n;for(let L of byJ[j])for(let {p,root} of L.primes)[a,m]=crt(a,m,H[L.l]-C*L.dy+root*q*C*L.dx,p);let lift=0;for(;;lift++){let z=a+BigInt(lift)*m,additions=new Set();for(let L of byJ[j]){let dx=q*C*L.dx,dy=z-H[L.l]+C*L.dy;additions.add(String(dx*dx+dy*dy))}if(additions.size===byJ[j].length&&[...additions].every(v=>!palette.has(v))){H.push(z);for(let v of additions)palette.add(v);break}assert(lift<10000,"lift cap")}liftCounts.push(lift)}
let A=[[],[]];for(let j=0;j<P;j++)for(let i=0;i<4;i++)for(let z=0;z<r;z++)A[(z+ph[i])%2].push({j,i,z,x:q*C*BigInt(X[j]+x[i]),y:H[j]+C*(h[i]+q*BigInt(z))});let S=new Set(),G=0n,coverage=0,allocated=0;let lookup=new Map(labels.map(L=>[L.j+","+L.l+","+L.dx+","+L.dy,L]));for(let L of labels){let dx=q*C*L.dx,dy=H[L.j]-H[L.l]+C*L.dy,d=dx*dx+dy*dy;for(let {p} of L.primes){assert(d%p===0n,"allocated p");allocated++}}
for(let a of A[0])for(let b of A[1]){let dx=a.x-b.x,dy=a.y-b.y,d=dx*dx+dy*dy;assert(d>0n,"disjoint");S.add(String(d));G=gcd(G,d);if(a.j===b.j){for(let block of blocks){assert(d%block[0]===0n,"internal block");coverage++}}else{let [u,v]=a.j>b.j?[a,b]:[b,a],xx=BigInt(X[u.j]-X[v.j]+x[u.i]-x[v.i]),yy=h[u.i]-h[v.i]+q*BigInt(u.z-v.z),L=lookup.get(u.j+","+v.j+","+xx+","+yy);assert(!!L,"label");for(let k=0;k<B;k++){assert(L.primes.some(e=>e.b===k&&d%e.p===0n),"mixed block");coverage++}}}assert(G===1n,"primitive");assert(S.size===palette.size&&[...S].every(v=>palette.has(v)),"complete actual palette");let triples=0;for(let side=0;side<2;side++)for(let a of A[side])if(a.i===0){let opp=A[1-side].filter(b=>b.j===a.j&&b.z===a.z&&b.i!==0);assert(opp.length===3,"three opposite");let d=opp.map(b=>(a.x-b.x)**2n+(a.y-b.y)**2n);assert(d.every(v=>v===d[0]),"triple actual");triples++}let height=[...A[0],...A[1]].reduce((s,p)=>[p.x,p.y].reduce((s,v)=>v>s?v:s,s),0n),saving=0;for(let z=height;z*10n<M;z*=10n)saving++;return {multiple:2*k,r,P,B,start,extra,n:A[0].length,q:String(q),h:h.map(String),D:D.map(String),origins:X,C:String(C),H:H.map(String),blocks:blocks.map(b=>b.map(Number)),internal: I.size,genericInternal:13*r/2-5,labels:labels.length,palette:S.size,fullPairs:A[0].length*A[1].length,coverage,allocated,triples,gcd:String(G),liftCounts,heightDigits:String(height).length,periodDigits:String(M).length,strictRatioPower:saving}}

function main(){return [scope(1,4,3,3,10000,3),scope(2,6,3,4,10000,5),scope(9,4,3,5,10000,7),scope(3,8,4,3,20000,3)]}
console.log(JSON.stringify(main(),null,2));
