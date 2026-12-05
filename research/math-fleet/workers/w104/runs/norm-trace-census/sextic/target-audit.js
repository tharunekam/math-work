function polyMul(a,b){let z=0n;while(b){if(b&1n)z^=a;a<<=1n;b>>=1n}return z}
function polyDiv(a,b){let q=0n;const degree=v=>v.toString(2).length;while(a&&degree(a)>=degree(b)){let k=BigInt(degree(a)-degree(b));a^=b<<k;q^=1n<<k}return [q,a]}
function resultant(){
function divided(A,B,k){let c=[];for(let i=0;i<=k;i++)c.push(((B>>BigInt(i))&1n?A:0n)^((A>>BigInt(i))&1n?B:0n));let p=Array(k);p[k-1]=c[k];for(let i=k-2;i>=0;i--)p[i]=c[i+1]^(p[i+1]<<1n);if(c[0]!==p[0]<<1n)throw Error('diagonal');return p}
const P=7n,d=3n,d2=polyMul(d,d),d3=polyMul(d2,d),d5=polyMul(d3,d2);
const f=divided(polyMul(2n,polyMul(P,P)),d5,5),h=divided(d3,polyMul(4n,P),4);
let n=f.length+h.length-2;let a=[];for(const [vec,cnt] of [[f,h.length-1],[h,f.length-1]])for(let i=0;i<cnt;i++)a.push(Array.from({length:n},(_,j)=>j>=i&&j<i+vec.length?vec[j-i]:0n));
let dp=[1n];for(let mask=1;mask<2**n;mask++){let i=mask.toString(2).split('1').length-2,res=0n;for(let j=0;j<n;j++)if((mask>>j)&1)res^=polyMul(a[i][j],dp[mask^(1<<j)]);dp.push(res)}let r=dp.at(-1),left=r,factors=[];for(let f=2n;f<=100000n&&left!==1n;f++){let k=0;while(polyDiv(left,f)[1]===0n){k++;left=polyDiv(left,f)[0]}if(k)factors.push([f.toString(2),k])}return {resultant:r.toString(2),factors,residual:left.toString(2)}}
function counts(g,poly){
const Q=2**g,exp=new Uint32Array(2*(Q-1)),log=new Int32Array(Q);log.fill(-1);let v=1;for(let i=0;i<Q-1;i++){if(log[v]>=0)return null;exp[i]=exp[i+Q-1]=v;log[v]=i;v*=2;if(v>=Q)v^=poly}if(v!==1)return null;let M=(a,b)=>a&&b?exp[log[a]+log[b]]:0,S=a=>M(a,a),inv=a=>exp[Q-1-log[a]],tr=new Uint8Array(Q);for(let a=0;a<Q;a++){let b=a,x=0;for(let j=0;j<g;j++){x^=b;b=S(b)}if(x>1)throw Error('trace');tr[a]=x}
let eight=0;let pairs=new Map(),traces=new Set();let downstairs=[1,1,1],upstairs=[0,0,0],H=0,J=0,split=0,cases=0;
let inf=g%3===0?3:0;upstairs.fill(inf);
for(let s=0;s<Q;s++){
 let d=s^1,P=S(s)^s^1;if(!P)continue;let f=M(d,inv(P)),h=s?inv(s)^M(s,inv(P)):null;
 let N=s===0?inf:s===1?3:0;
 if(s>1){let B=M(d,P),p=[0,1,0];for(let j=0;j<g;j++){let c=S(p[2]);p=[S(p[0]),M(B,c),S(p[1])^M(P,c)]}N=(p[0]===0&&p[1]===1&&p[2]===0)?3:0;if(N)split+=3;cases++}
 let chars=[1-2*tr[f],h===null?0:1-2*tr[h],h===null?0:1-2*tr[f^h]];
 for(let z=0;z<3;z++){downstairs[z]+=chars[z];upstairs[z]+=N*chars[z]}
 if(s>1&&tr[f]===0&&tr[h]===1){H++;J+=N;if(N===0){if(tr[s^1]===0)eight++;let T=M(M(s,S(P)),inv(M(S(S(d)),d))),R=M(M(d,S(d)),inv(M(S(s),P)));let tag=T+Q*R;let xs=pairs.get(tag)||[];xs.push(s);pairs.set(tag,xs);traces.add(T)}}
}
let e=g%2===0?1:0,c=g%3===0?3:0;
let A=downstairs[0]-downstairs[1]-downstairs[2],B=upstairs[0]-upstairs[1]-upstairs[2];
if(4*H!==Q+1-2*e-(1+(-1)**g)+A||4*J!==Q+1-2*e-c*(1+(-1)**g)+B||J%3||split+inf*2+3+2*e!==Q+1)throw Error('compactification');
return {g,eight,irreducible:H-J/3,distinct_trace:traces.size,distinct_target_pairs:pairs.size,collisions:Array.from(pairs.values()).filter(s=>s.length>1)}}
function primeFactors(n){let rest=n,fs=[];for(let t=2;t*t<=rest;t++){if(rest%t)continue;fs.push(t);while(!(rest%t))rest/=t}if(rest>1)fs.push(rest);return fs}
function primitive(g){const Q=2**g,M=Q-1,fs=primeFactors(M);for(let p=Q+1;p<2*Q;p+=2){function mul(x,y){let r=0;while(y){if(y&1)r^=x;y>>>=1;x*=2;if(x>=Q)x^=p}return r}function pow(k){let a=2,v=1;while(k){if(k&1)v=mul(v,a);a=mul(a,a);k>>>=1}return v}if(g===1)return 3;if(pow(M)===1&&fs.every(t=>pow(M/t)!==1))return p}throw Error('primitive')}

const r=resultant();if(r.resultant!=='1010101011011100011101100')throw Error('wrong resultant');
const fields=Array.from({length:16},(_,i)=>counts(i+1,primitive(i+1)));if(fields.some(x=>x.collisions.length))throw Error('unexpected repeated targets');
function octicCheck(){const m=285;function M(x,y){let r=0;while(y){if(y&1)r^=x;y>>=1;x*=2;if(x&256)x^=m}return r}function pow(x,k){let v=1;while(k){if(k&1)v=M(v,x);x=M(x,x);k>>=1}return v}function tr(x){let v=0;for(let i=0;i<8;i++){v^=x;x=M(x,x)}return v}let roots=[];for(let s=1;s<256;s++){let p=0;for(let bit of '110110001')p=M(s,p)^Number(bit);if(p)continue;let h=pow(s,254)^M(s,pow(M(s,s)^s^1,254));if(tr(h)!==0||pow(s,16)===s)throw Error('octic');roots.push(s)}if(roots.length!==8)throw Error('octic degree');return roots}
console.log(JSON.stringify({resultant:r,octic_roots:octicCheck(),fields},null,2));
