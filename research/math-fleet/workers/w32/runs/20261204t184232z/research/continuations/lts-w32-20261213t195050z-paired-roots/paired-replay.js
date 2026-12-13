function replay(){
const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){[a,b]=[b,a%b]}return a};
const conv=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
const product=a=>a.reduce((x,y)=>x*y,1n), sum=a=>a.reduce((x,y)=>x+y,0n);
function calc(b,q){
let M=1n;for(let k=1n;k<=BigInt(2*b);k++)M=M*k/gcd(M,k);
const pol=Array.from({length:b},(_,j)=>[M*M*BigInt(2*j*(2*j+1)),M*BigInt(4*j+1),1n]);
const basis=pol.map((_,j)=>pol.reduce((a,p,k)=>k===j?a:conv(a,p),[1n]));
const B=4n*BigInt(q-1)**2n*sum(basis.map(sum))**2n;
const T=[1n+M,1n+M*(2n+B/M)];
const Q=T.map(t=>Array.from({length:b},(_,j)=>(t+M*BigInt(2*j))*(t+M*BigInt(2*j+1))));
const P=Q.map(product), W=Q.map((z,h)=>z.map(x=>P[h]/x));
for(const z of Q)for(let i=0;i<b;i++)for(let j=i+1;j<b;j++)if(gcd(z[i],z[j])!==1n)throw Error("CRT");
const formal=new Set(),grams=new Set(),dist=[new Set(),new Set()];
let words=0;
const d=Array(b);
function walk(j,parity){
if(j<b){for(let x=1-q;x<q;x++)for(let y=1-q;y<q;y++){d[j]=[x,y];walk(j+1,(parity+x+y)&1)}return}
if(!parity)return;
words++;
let gv=[];
for(let k=0;k<b;k++)for(let l=k;l<b;l++)gv.push((d[k][0]*d[l][0]+d[k][1]*d[l][1])*(k===l?1:2));
grams.add(gv.join(","));
let fx=Array(2*b-1).fill(0n),fy=Array(2*b-1).fill(0n);
for(let k=0;k<b;k++)for(let l=0;l<fx.length;l++){fx[l]+=BigInt(d[k][0])*basis[k][l];fy[l]+=BigInt(d[k][1])*basis[k][l]}
const x2=conv(fx,fx),y2=conv(fy,fy);formal.add(x2.map((v,i)=>v+y2[i]).join(","));
for(let h=0;h<2;h++){const x=sum(W[h].map((w,i)=>w*BigInt(d[i][0]))),y=sum(W[h].map((w,i)=>w*BigInt(d[i][1])));dist[h].add(x*x+y*y)}
}
walk(0,0);
if(formal.size!==dist[1].size)throw Error("decoder");
let n=Math.floor(q**(2*b)/2),direct=[];
for(let h=0;h<2&&n<=512;h++){
let pts=[[],[]];
function points(j,parity,x,y,nonzero){if(j===b){if(q%2&&!nonzero)return;pts[parity].push([x,y]);return}
for(let u=0;u<q;u++)for(let v=0;v<q;v++)points(j+1,(parity+u+v)&1,x+W[h][j]*BigInt(u),y+W[h][j]*BigInt(v),nonzero||u!==0||v!==0)}
points(0,0,0n,0n,false);
if(pts.some(z=>z.length!==n)||new Set(pts.flat().map(p=>p.join(","))).size!==2*n)throw Error("points");
let vals=new Set(),pin=[];
for(let c=0;c<2;c++){let max=0;for(let [x,y] of pts[c]){let m=new Map();for(let [u,v] of pts[1-c]){let L=(x-u)**2n+(y-v)**2n;let k=(m.get(L)||0)+1;m.set(L,k);max=Math.max(max,k);vals.add(L)}}pin.push(max)}
if(vals.size!==dist[h].size||[...vals].some(x=>!dist[h].has(x)))throw Error("mixed");
direct.push(pin)
}
return {b,q,n,words,gram:grams.size,formal:formal.size,actual:dist.map(x=>x.size),direct,edges:direct.length?2*n*n:0,gcd:dist.map(x=>Number([...x].reduce(gcd,0n))),subperiod:W.every((w,h)=>2n*BigInt(q-1)*sum(w)<P[h])}
}
if(!(4n**50n*9n**9n*91n**91n*5n**50n<11n**50n*100n**100n))throw Error("entropy");
return [[2,3],[3,2],[3,3],[4,2],[5,2],[3,4],[4,3]].map(([b,q])=>calc(b,q))
}
console.log(JSON.stringify(replay()));
