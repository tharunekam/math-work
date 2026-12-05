const Z=BigInt, max=(...a)=>a.reduce((x,y)=>x>y?x:y), min=(...a)=>a.reduce((x,y)=>x<y?x:y), abs=x=>x<0n?-x:x;
function root(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function mod(a,b){a%=b;return a<0n?a+b:a}
function inv(a,m){let x=0n,y=1n,b=m;while(a){let q=b/a;[b,a]=[a,b%a];[x,y]=[y,x-q*y]}if(b!==1n)throw Error('inverse');return mod(x,m)}
function factor(n){let f=[];for(let p=2;p*p<=n;p+=(p===2?1:2)){if(n%p)continue;let e=0;while(n%p===0){n/=p;e++}f.push([p,e])}if(n>1)f.push([n,1]);return f}
function kernel(n){return factor(n).reduce((v,[p,e])=>e%2?p*v:v,1)}
function divs(n,sq=false){return factor(n).reduce((v,[p,e])=>{let a=[];for(let i=0;i<=(sq?1:e);i++)for(let h of v)a.push(h*p**i);return a},[1])}
function support(abc){let dom=abc.map((a,i)=>divs(abc.reduce((v,b,j)=>i===j?v:v*Math.abs(a-b),1),true).filter(d=>gcd(Z(a),Z(d))===1n));let s=dom[0].flatMap(u=>dom[1].map(v=>[u,v,kernel(u*v)]).filter(a=>dom[2].includes(a[2])));for(let m of [64,81,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,125,169,289,529,2809]){const r=Array.from({length:m},(_,i)=>i);let cs=new Map;for(let [i,a]of abc.entries())for(let d of new Set(s.map(x=>x[i]))){let g=new Set(r.map(x=>d*(x*x%m)%m));cs.set(i+','+d,r.filter(t=>g.has((1+a*t)%m)))}s=s.filter(w=>{const [u,v,h]=w.map((d,i)=>cs.get(i+','+d));const V=new Set(v),H=new Set(h);return u.some(t=>V.has(t)&&H.has(t))})}return s.sort((x,y)=>x[0]-y[0]||x[1]-y[1])}
function unit(d){let s=root(d),p=0n,q=1n,t=s,A=1n,B=0n,C=0n,H=1n;for(;;){[A,B]=[A*t+B,A];[C,H]=[C*t+H,C];p=t*q-p;q=(d-p*p)/q;if(q===1n&&A*A-d*C*C===1n)return [A,C];t=(s+p)/q}}
function modroots(d,p,e){let a=[0n],m=1n;for(let j=0;j<e;j++){let M=m*p,b=[];for(let x of a)for(let l=0n;l<p;l++){let z=x+l*m;if(mod(z*z-d,M)===0n)b.push(z)}a=b;m=M}return a}
const storeOrbits=new Map;
function orbit(d,k){const key=d+','+k;if(storeOrbits.has(key))return storeOrbits.get(key);let [P,Q]=unit(d),s=root(d),rep=new Map([[String(k),[k,0n]]]),str=[[1n,0n]];for(let [p,e]of factor(Number(k))){let pp=Z(p),local=[[1n,[0n]]];for(let j=1;j<=e;j++){let m=pp**Z(2*j),rr=modroots(d,pp,2*j);if(rr.length)local.push([m,rr])}let ny=[];for(let [n,z] of str)for(let [m,rs] of local)for(let r of rs){let t=m===1n?0n:mod((r-z)*inv(n,m),m);ny.push([n*m,z+n*t])}str=ny}for(let [m,z]of str){let g=k/root(m),limit=k*P,p=-z,q=m,A=1n,B=0n,C=0n,H=1n,sg=1n;let Vmax=root((limit*limit-k*k)/d)/g;for(;;){let vv=p+s+(q<0n?1n:0n);let a=vv/q;if(vv%q!==0n&&(vv<0n)!==(q<0n))a--;[A,B]=[A*a+B,A];[C,H]=[C*a+H,C];if(C>Vmax)break;p=a*q-p;q=(d-p*p)/q;sg=-sg;if(q!==sg||C===0n)continue;let u=(m*A+z*C)*g,v=C*g;if(u>0n&&u<limit&&u*u-d*v*v===k*k)rep.set(String(u),[u,v])}}
let v={P,Q,rs:[...rep.values()].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0)};storeOrbits.set(key,v);return v}
function exact(abc,ds,x){return x>0n&&abc.every((a,i)=>{let h=Z(ds[i]),n=Z(a)*x+1n;return n%h===0n&&root(n/h)**2n===n/h})}
function json(v){return JSON.stringify(v,(k,x)=>typeof x==='bigint'?String(x):x)}
const primeRoots=new Map;
function rootsAt(D,p,j){const N=p**Z(j),key=[D%N,p,j].join('/');if(!primeRoots.has(key))primeRoots.set(key,modroots(D,p,j));return primeRoots.get(key)}
function projection(t0,exponent){const t=Z(t0),b=12n*t+7n,c=(t+1n)*b+1n,k=b-1n,H=10n**Z(exponent),limit=2n*b*H+b+1n;
const primes=[...new Set([t+1n,b,3n*t+1n,4n*t+1n].flatMap(n=>factor(Number(n)).map(a=>a[0])))],ds=primes.reduce((ds,p)=>ds.concat(ds.map(h=>h*Z(p))),[1n]),fs=factor(Number(k));let output=new Set,streams=0,candidates=0,steps=0,closed=0;
let local=[64,81,25,49,121,169,289].map(M=>{let rr=new Set(Array.from({length:M},(_,x)=>x*x%M)),bb=Number(b%Z(M)),cc=Number(c%Z(M)),r1=[],r2=[];for(let x=0;x<M;x++){r1[x]=(1+cc*x)%M;r2[x]=(1+x)*(1+bb*x)%M}let cache=[];return h=>{let d=Number(h%Z(M));if(cache[d]!==undefined)return cache[d];let sq=new Set([...rr].map(z=>d*z%M)),ok=false;for(let x=0;x<M&&!ok;x++)if(sq.has(r1[x])&&sq.has(r2[x]))ok=true;return cache[d]=ok}});
function test(U){if(U<=b+1n||U>limit)return;let a=U-b-1n;if(a%(2n*b))return;let x=a/(2n*b),F=(1n+x)*(1n+b*x)*(1n+c*x);candidates++;if(root(F)**2n===F)output.add(String(x))}
for(let h of ds){if(!local.every(f=>f(h)))continue;closed++;let D=b*h,s=root(D);if(s*s===D){for(let d of divs(Number(k*k))){let u=Z(d),v=k*k/u;if(u<=v&&(u+v)%2n===0n&&(v-u)%(2n*s)===0n)test((u+v)/2n)}continue}
let cs=[[1n,0n]];for(let [p0,ex]of fs){let p=Z(p0),ls=[[1n,[0n]]];for(let j=1;j<=ex;j++){let m=p**Z(2*j),rr=rootsAt(D,p,2*j);if(rr.length)ls.push([m,rr])}let ds=[];for(let [n,z]of cs)for(let [m,rs]of ls)for(let r of rs){let l=m===1n?0n:mod((r-z)*inv(n,m),m);ds.push([n*m,z+n*l])}cs=ds}let maxY=root((limit*limit-k*k)/D);streams+=cs.length;for(let [m,z]of cs){let g=k/root(m),vmax=maxY/g,p=-z,q=m,A=1n,B=0n,C=0n,W=1n,sign=1n;for(;;){let n=p+s+(q<0n?1n:0n),v=n/q;if(n%q!==0n&&(n<0n)!==(q<0n))v--;[A,B]=[A*v+B,A];[C,W]=[C*v+W,C];if(C>vmax)break;steps++;p=v*q-p;q=(D-p*p)/q;sign=-sign;if(q!==sign||!C)continue;let U=g*(m*A+z*C),V=g*C;if(U>0n&&U<=limit){if(U*U-D*V*V!==k*k)throw Error('norm');test(U)}}}}
return {t:t0,exponent,supports:ds.length,survive:closed,streams,candidates,steps,marks:[...output].sort((x,y)=>Z(x)<Z(y)?-1:1)}}

for(const t of [7,33,44,808,10936,47905])console.log(json(projection(t,700)));
