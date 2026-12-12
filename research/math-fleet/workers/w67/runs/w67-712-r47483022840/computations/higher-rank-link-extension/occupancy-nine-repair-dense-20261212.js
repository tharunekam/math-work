// Exact replay of the ten-label nine-complement certificate.
const M=[308,394,196,7,82,105,145], W=[2,2,1,1,1,2,1];
function ck(x){if(!x)throw Error("assertion failed")}
const deg=(w,i)=>M.reduce((s,m,j)=>s+((m>>i)&1)*w[j],0);
let pairs=0;for(const x of M)for(const y of M){ck(x&y);pairs++}
ck(W.reduce((x,y)=>x+y,0)===10);for(let i=0;i<9;i++)ck(deg(W,i)===4);
const g=Array(7).fill(Infinity),witness=Array(7);let submultisets=0;
function go(z){if(z.length<M.length){for(let i=0;i<=W[z.length];i++)go([...z,i]);return}submultisets++;const q=z.reduce((a,b)=>a+b,0),r=q-Math.max(...Array.from({length:9},(_,i)=>deg(z,i)));for(let b=0;b<=r;b++)if(q<g[b]){g[b]=q;witness[b]=z}}
go([]);ck(g.join(",")==="0,3,4,6,7,9,10");
let rankChecks=0, strictFibreGains=0, physicalPairChecks=0;
const old=[0,3,4,6,7,9,11,13,14,16];
for(let r=3;r<=300;r++){let a=Math.floor(r/6),b=r%6,q=10*a+g[b],w=W.map((v,i)=>v*a+witness[b][i]);ck(w.reduce((s,v)=>s+v,0)===q);ck(q-Math.max(...Array.from({length:9},(_,i)=>deg(w,i)))>=r);let labels=[];for(let i=0;i<M.length;i++)for(let j=0;j<w[i];j++)labels.push(M[i]);for(let i=0;i<q;i++)for(let j=i+1;j<q;j++){ck(labels[i]&labels[j]);physicalPairChecks++}rankChecks++;const prior=17*Math.floor(r/10)+old[r%10];if(q<prior)strictFibreGains++}
function fact(n){let x=1n;for(let i=2n;i<=BigInt(n);i++)x*=i;return x}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
let q=10,r=6,num=fact(r)*(fact(q)/fact(r)/fact(q-r)-9n),den=BigInt(q)**BigInt(r)-BigInt(q),d=gcd(num,den);
const receipt={maskPairs:pairs,submultisets,residualCosts:g,residualWitnesses:witness,rankChecks,physicalPairChecks,strictFibreGains,example:{k:8,r:6,numerator:String(num/d),denominator:String(den/d)}};
console.log(JSON.stringify(receipt,null,2));
