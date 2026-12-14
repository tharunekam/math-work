function replay(data){
const out=[];
for(const x of data){
let W=[];for(const [a,b] of x.reps){let X=2*a-b,Y=b;for(let j=0;j<6;j++){W.push([X,Y]);let U=(X-3*Y)/2,V=(X+Y)/2;if(!Number.isInteger(U)||!Number.isInteger(V))throw Error("rotation");X=U;Y=V}}
const n=x.n,m=2*n,colors=x.best.bits;
if(new Set(W.map(z=>z.join(","))).size!==m||[...colors].filter(c=>c==="1").length!==n)throw Error("size");
const mod=t=>(t%x.q+x.q)%x.q;
for(const r of [x.r,mod(-1-x.r)]){let S=new Set([0]);for(const [X,Y] of W)S.add(mod((X+Y)/2+r*Y));if(S.size!==x.q)throw Error("residue")}
const norm=(p,q)=>((p[0]-q[0])**2+3*(p[1]-q[1])**2)/4;
let E=new Map(),mixed=new Set(),edges=0;
for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){const L=norm(W[i],W[j]);if(!Number.isInteger(L)||L===0)throw Error("norm");if(!E.has(L))E.set(L,[]);E.get(L).push(i,j);if(colors[i]!==colors[j]){mixed.add(L);edges++}}
const sorted=a=>[...a].sort((a,b)=>a-b);
if(edges!==n*n||JSON.stringify(sorted(mixed))!==JSON.stringify(x.best.labels))throw Error("palette");
let forced=[],connected=[],splitConnected=[];
function splitOnly(L){for(let p=2;p*p<=L;p++)if(L%p===0){if(p%3!==1)return false;while(L%p===0)L/=p}return L===1||L%3===1}
for(let [L,e] of E){let G=Array.from({length:m},()=>[]);for(let k=0;k<e.length;k+=2){const i=e[k],j=e[k+1];G[i].push(j);G[j].push(i)}let visited=new Uint8Array(m),sizes=[];
for(let i=0;i<m;i++)if(!visited[i]){let Q=[i];visited[i]=1;for(let k=0;k<Q.length;k++)for(let j of G[Q[k]])if(!visited[j]){visited[j]=1;Q.push(j)}sizes.push(Q.length)}
if(sizes.length===1){connected.push(L);if(splitOnly(L))splitConnected.push(L)}
// Independent balance test: process non-singleton sizes in ordinary Boolean DP,
// then fill the remaining deficit with singleton components.
let singles=sizes.filter(k=>k===1).length,dp=new Uint8Array(n+1);dp[0]=1;
for(let s of sizes)if(s>1&&s<=n)for(let k=n;k>=s;k--)if(dp[k-s])dp[k]=1;
let ok=false;for(let k=Math.max(0,n-singles);k<=n;k++)if(dp[k]){ok=true;break}
if(!ok)forced.push(L)}
if(JSON.stringify(sorted(forced))!==JSON.stringify(x.forced))throw Error("unavoidable");
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
out.push({q:x.q,n,edges,K:mixed.size,ambientEdges:m*(m-1)/2,forced:forced.length,connected:sorted(connected),splitConnected:sorted(splitConnected),gcd:sorted(mixed).reduce(gcd),R2:Math.max(...W.map(z=>(z[0]**2+3*z[1]**2)/4)),antipodalSame:W.filter((_,i)=>colors[i]===colors[i-i%6+(i%6+3)%6]).length/2})
}
return out
}
const fs=require('fs'); console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2]||'color_equations.json','utf8')))));
