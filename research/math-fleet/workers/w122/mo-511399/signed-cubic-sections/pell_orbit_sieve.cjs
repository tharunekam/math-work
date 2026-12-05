function gcd(a,b){return b?gcd(b,a%b):Math.abs(a)}
function mod(a,p){return ((a%p)+p)%p}
function power(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r}
function config(p){let a=1,b=0,r=0;do{[a,b]=[(23*a+132*b)%p,(4*a+23*b)%p];r++}while(b&&r<2*p+4);if(b)throw Error("order");return r}
function primes(L,max){let a=[];for(let p=5;p<=max;p+=2){if(p===11)continue;let ok=true;for(let i=3;i*i<=p;i+=2)if(p%i===0){ok=false;break}if(ok){let r=config(p);if(L%r===0)a.push([p,r])}}return a}
function pmul(a,b,p){if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return c}
function peval(a,x,p){let v=0;for(let i=a.length-1;i>=0;i--)v=(v*x+mod(a[i],p))%p;return v}
function trim(a){while(a.length&&a[a.length-1]===0)a.pop();return a}
function rem(a,b,p){a=a.slice();let inv=power(b.at(-1),p-2,p);while(a.length>=b.length){let j=a.length-b.length,c=inv*a.at(-1)%p;for(let i=0;i<b.length;i++)a[i+j]=mod(a[i+j]-c*b[i],p);trim(a)}return a}
function hasRoot(a,p){trim(a);if(!a.length)return true;if(a.length<=2)return a.length===2;if(p<=47){for(let x=0;x<p;x++)if(!peval(a,x,p))return true;return false}
if(a.length===3){let D=mod(a[1]*a[1]-4*a[0]*a[2],p);return !D||power(D,(p-1)/2,p)===1}
let res=[1],x=[0,1],k=p;while(k){if(k%2)res=rem(pmul(res,x,p),a,p);x=rem(pmul(x,x,p),a,p);k=Math.floor(k/2)}while(res.length<2)res.push(0);res[1]=mod(res[1]-1,p);trim(res);while(res.length){let nxt=rem(a,res,p);a=res;res=nxt}return a.length>1}
function divideLinear(a,x,p){let b=Array(a.length-1);b[b.length-1]=a.at(-1);for(let j=b.length-2;j>=0;j--)b[j]=(a[j+1]+b[j+1]*x)%p;if((a[0]+b[0]*x)%p)throw Error("not divisible");return b}
function subsets(){let out=[];for(let miss=5;miss>=-1;miss--){let idx=Array.from({length:6},(_,i)=>i).filter(i=>i!==miss);out.push(idx)}return out}
function chart(f,m,p){if(m==null)return null;
const raw=(arr,key)=>{const d=peval(f[key],m,p);if(!d)return null;const v=power(d,p-2,p);return arr.map(a=>peval(a,m,p)*v%p)};
const xs=raw(f.inputs,'input_denominator'),ys=raw(f.ordinates,'ordinate_denominator'),aa=raw(f.coefficients,'coefficient_denominator');if(!xs||!ys||!aa)return null;
let surface=[1];for(const a of aa)surface=pmul(surface,[1,a],p);
for(let i=0;i<6;i++)if((ys[i]*ys[i]-peval(surface,xs[i],p))%p)throw Error("chart mismatch");
return {xs,ys,surface}}
function rootsOnChart(c,p,subset,needed){const signs=1<<(subset.length-1);if(!c)return Array(signs).fill(true);const xs=subset.map(i=>c.xs[i]),ys=subset.map(i=>c.ys[i]);if(new Set(xs).size<xs.length)return Array(signs).fill(true);
const basis=xs.map((x,i)=>{let a=[ys[i]],d=1;for(let j=0;j<xs.length;j++)if(i!==j){a=pmul(a,[mod(-xs[j],p),1],p);d=mod(d*(x-xs[j]),p)}d=power(d,p-2,p);return a.map(u=>u*d%p)});
return Array.from({length:signs},(_,z)=>{if(needed&&!needed[z])return true;let q=basis[0].slice();for(let i=1;i<xs.length;i++){let sg=(z>>(xs.length-1-i))&1?-1:1;for(let j=0;j<q.length;j++)q[j]=mod(q[j]+sg*basis[i][j],p)}let a=pmul(q,q,p);
for(let j=0;j<c.surface.length;j++)a[j]=mod(a[j]-c.surface[j],p);for(let x of xs)a=divideLinear(a,x,p);return hasRoot(a,p)})}
function advance(f,p,r,states,L){const ss=[[5,1],[17,3]],sub=subsets(),all=(1n<<BigInt(L))-1n,rep=all/((1n<<BigInt(r))-1n);let caches=new Map();
for(let s=0;s<2;s++){let [u,v]=ss[s];const wants=states[s].map(a=>BigInt('0x'+a)),blocks=Array(128).fill(0n);for(let n=0;n<r;n++){
const bit=1n<<BigInt(n),cycle=bit*rep;const m=v%p?u*power(v%p,p-2,p)%p:null;let result=caches.get(m);
if(!result){result=Array(128).fill(undefined);caches.set(m,result)}
const relevant=wants.map(q=>!!(q&cycle));let c;
for(let si=0,off=0;si<sub.length;si++){let len=1<<(sub[si].length-1);
const calc=Array.from({length:len},(_,i)=>relevant[off+i]&&result[off+i]===undefined);
if(calc.some(Boolean)){if(c===undefined)c=chart(f,m,p);let rr=rootsOnChart(c,p,sub[si],calc);for(let i=0;i<len;i++)if(calc[i])result[off+i]=rr[i]}
for(let i=0;i<len;i++)if(relevant[off+i]&&result[off+i])blocks[off+i]|=bit;off+=len}
[u,v]=[(23*u+132*v)%p,(4*u+23*v)%p]}
states[s]=wants.map((q,i)=>(q&(blocks[i]*rep)).toString(16))}
return states}
function tally(states){let sums=Array(128).fill(0);for(const row of states)for(let i=0;i<128;i++)for(let ch of row[i])sums[i]+=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4][parseInt(ch,16)];return sums}
const fs = require('node:fs');
const f = JSON.parse(fs.readFileSync(__dirname + '/five-conic-family.json', 'utf8'));
const L=5040, pp=primes(L,3000), word=((1n<<BigInt(L))-1n).toString(16);
let states=[Array(128).fill(word),Array(128).fill(word)];
for (const [p,r] of pp) states=advance(f,p,r,states,L);
const residueLists=states.map(entries=>entries.map(v=>{
 let bits=BigInt('0x'+v); if(bits===(1n<<BigInt(L))-1n)return 'all';
 const list=[];for(let n=0;bits;n++,bits>>=1n)if(bits&1n)list.push(n);return list;
}));
const receipt={period:L,primes:pp,seeds:[[5,1],[17,3]],residues:residueLists};
console.log(JSON.stringify(receipt));
