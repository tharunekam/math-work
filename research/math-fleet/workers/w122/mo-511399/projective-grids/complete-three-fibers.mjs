import { pathToFileURL } from 'node:url';

const Z=BigInt, max=(...a)=>a.reduce((x,y)=>x>y?x:y), min=(...a)=>a.reduce((x,y)=>x<y?x:y), abs=x=>x<0n?-x:x;
function root(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function mod(a,b){a%=b;return a<0n?a+b:a}
function inv(a,m){let x=0n,y=1n,b=m;while(a){let q=b/a;[b,a]=[a,b%a];[x,y]=[y,x-q*y]}if(b!==1n)throw Error('inverse');return mod(x,m)}
function factor(n){let f=[];for(let p=2;p*p<=n;p+=(p===2?1:2)){if(n%p)continue;let e=0;while(n%p===0){n/=p;e++}f.push([p,e])}if(n>1)f.push([n,1]);return f}
function kernel(n){return factor(n).reduce((v,[p,e])=>e%2?p*v:v,1)}
function divs(n,sq=false){return factor(n).reduce((v,[p,e])=>{let a=[];for(let i=0;i<=(sq?1:e);i++)for(let h of v)a.push(h*p**i);return a},[1])}
function support(abc, extraModuli=[]){let dom=abc.map((a,i)=>divs(abc.reduce((v,b,j)=>i===j?v:v*Math.abs(a-b),1),true).filter(d=>gcd(Z(a),Z(d))===1n));let s=dom[0].flatMap(u=>dom[1].map(v=>[u,v,Number(Z(u)*Z(v)/gcd(Z(u),Z(v))**2n)]).filter(a=>dom[2].includes(a[2])));for(let m of [64,81,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,125,169,289,529,2809,...extraModuli]){const r=Array.from({length:m},(_,i)=>i);let cs=new Map;for(let [i,a]of abc.entries())for(let d of new Set(s.map(x=>x[i]))){let g=new Set(r.map(x=>d*(x*x%m)%m));cs.set(i+','+d,r.filter(t=>g.has((1+a*t)%m)))}s=s.filter(w=>{const [u,v,h]=w.map((d,i)=>cs.get(i+','+d));const V=new Set(v),H=new Set(h);return u.some(t=>V.has(t)&&H.has(t))})}return s.sort((x,y)=>x[0]-y[0]||x[1]-y[1])}
function unit(d){let s=root(d),p=0n,q=1n,t=s,A=1n,B=0n,C=0n,H=1n;for(;;){[A,B]=[A*t+B,A];[C,H]=[C*t+H,C];p=t*q-p;q=(d-p*p)/q;if(q===1n&&A*A-d*C*C===1n)return [A,C];t=(s+p)/q}}
function powmod(a,b,p){let v=1n;for(;b;b>>=1n,a=a*a%p)if(b&1n)v=v*a%p;return v}
function modroots(d,p,e){if(p===2n){let a=[0n],m=1n;for(let i=0;i<e;i++){let n=2n*m;a=a.flatMap(v=>[v,v+m]).filter(v=>mod(v*v-d,n)===0n);m=n}return a}
let x=mod(d,p);if(!x){if(d%(p*p)===0n)throw Error('squarefree radicand');return e===1?[0n]:[]}
if(powmod(x,(p-1n)/2n,p)!==1n)return[];let q=p-1n,s=0;while(!(q&1n)){s++;q>>=1n}let y;if(s===1)y=powmod(x,(p+1n)/4n,p);else{let n=2n;while(powmod(n,(p-1n)/2n,p)===1n)n++;let c=powmod(n,q,p),t=powmod(x,q,p),m=s;y=powmod(x,(q+1n)/2n,p);while(t!==1n){let j=1,z=t*t%p;while(z!==1n){z=z*z%p;j++}let b=powmod(c,1n<<Z(m-j-1),p);y=y*b%p;t=t*b%p*b%p;c=b*b%p;m=j}}
let M=p;for(let j=1;j<e;j++){let z=mod(-(y*y-d)/M*inv(mod(2n*y,p),p),p);y+=z*M;M*=p}if(mod(y*y-d,M))throw Error('modular root');return [y,M-y]}
const storeOrbits=new Map;
function orbit(d,k){const key=d+','+k;if(storeOrbits.has(key))return storeOrbits.get(key);let [P,Q]=unit(d),s=root(d),rep=new Map([[String(k),[k,0n]]]),str=[[1n,0n]];for(let [p,e]of factor(Number(k))){let pp=Z(p),local=[[1n,[0n]]];for(let j=1;j<=e;j++){let m=pp**Z(2*j),rr=modroots(d,pp,2*j);if(rr.length)local.push([m,rr])}let ny=[];for(let [n,z] of str)for(let [m,rs] of local)for(let r of rs){let t=m===1n?0n:mod((r-z)*inv(n,m),m);ny.push([n*m,z+n*t])}str=ny}for(let [m,z]of str){let g=k/root(m),limit=k*P,p=-z,q=m,A=1n,B=0n,C=0n,H=1n,sg=1n;let Vmax=root((limit*limit-k*k)/d)/g;for(;;){let vv=p+s+(q<0n?1n:0n);let a=vv/q;if(vv%q!==0n&&(vv<0n)!==(q<0n))a--;[A,B]=[A*a+B,A];[C,H]=[C*a+H,C];if(C>Vmax)break;p=a*q-p;q=(d-p*p)/q;sg=-sg;if(q!==sg||C===0n)continue;let u=(m*A+z*C)*g,v=C*g;if(u>0n&&u<limit&&u*u-d*v*v===k*k)rep.set(String(u),[u,v])}}
let v={P,Q,rs:[...rep.values()].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0)};storeOrbits.set(key,v);return v}
function exact(abc,ds,x){return x>0n&&abc.every((a,i)=>{let h=Z(ds[i]),n=Z(a)*x+1n;return n%h===0n&&root(n/h)**2n===n/h})}
function json(v){return JSON.stringify(v,(k,x)=>typeof x==='bigint'?String(x):x)}
const prec=1024n,S=1n<<prec,ceil=(a,b)=>-floor(-a,b),floor=(a,b)=>{let q=a/b;return a<0n&&a%b?q-1n:q};
function atanh(u,v){let a=floor(u*S,v),b=ceil(u*S,v),aa=floor(a*a,S),bb=ceil(b*b,S),xx=a,yy=b,lo=0n,hi=0n;for(let i=0n;i<352n;i++){let j=2n*i+1n;lo+=xx/j;hi+=ceil(yy,j);xx=xx*aa/S;yy=ceil(yy*bb,S)}return [lo*2n,hi*2n+2n]}
const ln2=atanh(1n,3n),logcache=new Map;
function lscaled(t){let k=Z(t.toString(2).length)-1n-prec;if(k<0n)throw Error('negative log');let base=S<<k;let [l,h]=atanh(t-base,t+base);return [k*ln2[0]+l,k*ln2[1]+h]}
function logel(x,d,y){let key=x+','+y+','+d;if(logcache.has(key))return logcache.get(key);let t=x*S+root(d*y*y*S*S),l=lscaled(t)[0],h=lscaled(t+(y===0n?0n:1n))[1];logcache.set(key,[l,h]);return [l,h]}
function intervalDiv(a,b){return [min(...a.flatMap(x=>b.map(y=>floor(x*S,y)))),max(...a.flatMap(x=>b.map(y=>ceil(x*S,y))))]}
function red(t,m,M,P,D){let a=t[0]+t[1],b=2n*S,pa=0n,pb=1n,qa=1n,qb=0n;for(;b;){let w=a/b;[a,b]=[b,a%b];let p=w*pb+pa,q=w*qb+qa;[pa,pb]=[pb,p];[qa,qb]=[qb,q];if(q<=6n*M)continue;let lo=q*m[0],hi=q*m[1],r=floor(lo+hi+S,2n*S);lo-=r*S;hi-=r*S;if(lo*hi<=0n||2n*max(abs(lo),abs(hi))>=S)continue;let slack=min(abs(lo),abs(hi))-M*max(abs(q*t[0]-p*S),abs(q*t[1]-p*S));if(slack*1000n<=S)continue;let K=1,pow=P;while(pow<=1000n*D*q){pow*=P;K++}return [p,q,r,K]}throw Error('inconclusive precision')}
function mergeSF(x,y){let a=Z(x),b=Z(y);return Number(a*b/gcd(a,b)**2n)}
function squarefreeProduct(a,b){a=Z(a);b=Z(b);return a*b/gcd(a,b)**2n}
function classField(abc,ds,i,j){return squarefreeProduct(squarefreeProduct(kernel(abc[i]),kernel(abc[j])),squarefreeProduct(ds[i],ds[j]))}
function divisorsOfSquare(n){
  return factor(Number(abs(n))).reduce((prior,[p,e])=>{
    const result=[];
    for(const d of prior)for(let i=0,v=d;i<=2*e;i++,v*=Z(p))result.push(v);
    return result;
  },[1n]);
}
function solve(abc,ds,save=false){let [a,b,c]=abc.map(Z),D=(i,j)=>classField(abc,ds,i,j);for(let [i,j] of [[0,1],[0,2],[1,2]])if(D(i,j)===1n){let A=Z(abc[i]),B=Z(abc[j]),k=B-A,sol=[];for(let z of divisorsOfSquare(k)){let u=Z(z),v=k*k/u;if(u>v||(u+v)%2n)continue;let w=(u+v)/2n-A-B;if(w%(2n*A*B)===0n&&exact(abc,ds,w/(2n*A*B)))sol.push(String(w/(2n*A*B)))}return {ds,split:[i,j],sol}}
let d=Z(D(0,1)),e=Z(D(0,2));if(d===e)throw Error('unexpected');let F=orbit(d,abs(b-a)),G=orbit(e,abs(c-a));let l1=logel(F.P,d,F.Q),l2=logel(G.P,e,G.Q);let tau=intervalDiv(l1,l2),N=2n*a*(c-b)+b*abs(c-a),D0=4n*N;
let bits=max(a,b,c,N,F.P,G.P,(b-a)**2n,(c-a)**2n,...F.rs.map(x=>x[0]),...G.rs.map(x=>x[0])).toString(2).length;
let M=(10n**18n*(256n*Z(bits+1))**3n)**2n,maxk=0,sol=new Set,witnesses=[];
for(let [u,v]of F.rs){let K=0,line=[];for(let [x,y]of G.rs){let L=logel(c*u,d,c*v),R=logel(b*x,e,b*y);let mu=intervalDiv([L[0]-R[1],L[1]-R[0]],l2);let row=red(tau,mu,M,F.P,D0);K=Math.max(K,row[3]);if(save)line.push(row)}if(save)witnesses.push(line);maxk=Math.max(maxk,K);let un=F.P*u+d*F.Q*v;for(let i=0;i<=K;i++){let num=u-a-b,den=2n*a*b;if(num%den===0n&&exact(abc,ds,num/den))sol.add(String(num/den));[u,un]=[un,2n*F.P*un-u]}}
return {ds,orbits:[F.rs.length,G.rs.length],K:maxk,sol:[...sol],...(save?{witnesses}:{})}}
function full(abc,save){return support(abc).map(ds=>solve(abc,ds,save))}
const VP=1056n,V=1n<<VP;
function ceilRoot(n){let a=root(n);return a*a===n?a:a+1n}
function logMantissa(a,b){for(let i=0;i<8;i++){a=root(a*V);b=ceilRoot(b*V)}
let u=a-V,v=b-V,l=u,h=v,lo=0n,hi=0n;
for(let j=1n;j<=192n;j++){if(j%2n){lo+=floor(l,j);hi+=ceil(h,j)}else{lo-=ceil(h,j);hi-=floor(l,j)}l=l*u/V;h=ceil(h*v,V)}
return [256n*lo,256n*(hi+ceil(h,193n))]}
const logTwo=logMantissa(2n*V,2n*V),log2cache=new Map;
function vl(t){let k=Z(t.toString(2).length)-VP-1n,m=1n<<k;let [l,h]=logMantissa(t/m,ceil(t,m));return [l+k*logTwo[0],h+k*logTwo[1]]}
function alternateLog(x,d,y){let key=x+','+d+','+y;if(log2cache.has(key))return log2cache.get(key);let L=x*V+root(y*y*d*V*V),H=x*V+ceilRoot(y*y*d*V*V);let z=[vl(L)[0],vl(H)[1]];log2cache.set(key,z);return z}
function vd(a,b){return [min(...a.flatMap(x=>b.map(y=>floor(x*V,y)))),max(...a.flatMap(x=>b.map(y=>ceil(x*V,y))))]}
function checkAll(abc,rows,ordered=support(abc)){let [a,b,c]=abc.map(Z);if(ordered.length!==rows.length)throw Error('coverage');let hits=[],cnt=0;
for(let [j,row]of rows.entries()){let ds=row.ds;if(String(ds)!==String(ordered[j]))throw Error('class');if(row.split){if(String(solve(abc,ds).sol)!==String(row.sol))throw Error('split');hits.push(...row.sol);continue}
let dsq=(i,j)=>classField(abc,ds,i,j),d=dsq(0,1),e=dsq(0,2),F=orbit(d,abs(b-a)),G=orbit(e,abs(c-a)),l1=alternateLog(F.P,d,F.Q),l2=alternateLog(G.P,e,G.Q),tau=vd(l1,l2),N=2n*a*(c-b)+b*abs(c-a),Y=max(a,b,c,N,F.P,G.P,(b-a)**2n,(c-a)**2n,...F.rs.map(x=>x[0]),...G.rs.map(x=>x[0])),M=(10n**18n*(256n*Z(Y.toString(2).length+1))**3n)**2n;
if(String(row.orbits)!==String([F.rs.length,G.rs.length]))throw Error('orbits');let found=[];
for(let [i,[u,v]]of F.rs.entries()){let K=0;for(let [j,[x,y]]of G.rs.entries()){let L=alternateLog(c*u,d,c*v),R=alternateLog(b*x,e,b*y),mu=vd([L[0]-R[1],L[1]-R[0]],l2);
let [p,q,r,k]=row.witnesses[i][j].map(Z),lo=q*mu[0]-r*V,hi=q*mu[1]-r*V,dz=max(abs(q*tau[0]-p*V),abs(q*tau[1]-p*V));if(lo*hi<=0n||2n*max(abs(lo),abs(hi))>=V||1000n*(min(abs(lo),abs(hi))-M*dz)<=V||F.P**k<=4000n*N*q)throw Error('gap');K=Math.max(K,Number(k));cnt++}
for(let n=0;n<=K;n++){let z=u-a-b,den=2n*a*b;if(z>0n&&z%den===0n){let x=z/den;if(abc.every((t,i)=>{let n=(1n+Z(t)*x)*Z(ds[i]);return root(n)**2n===n}))found.push(String(x))}[u,v]=[F.P*u+d*F.Q*v,F.Q*u+F.P*v]}}
if(String(found.sort())!==String([...row.sol].sort()))throw Error('witness');hits.push(...found)}
return {abc,classes:rows.length,pairs:cnt,marks:hits.map(Number).sort((x,y)=>x-y),max_index:Math.max(...rows.map(r=>r.K||0))}}

export { support, solve, checkAll, orbit, powmod, exact, root, mod, inv, factor, modroots, unit };

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
const args=process.argv.slice(2);
for(const abc of [[3,143,1477],[1,4,1961],[1,6,59149]]){
  const rows=full(abc,true);
  const result=checkAll(abc,rows);
  console.log(json(args.includes('--certificates')?{...result,rows}:result));
}
}
