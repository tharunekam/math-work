function verify(){
const p=[1,3,9],V=Array.from({length:27},(_,i)=>p.map(x=>Math.floor(i/x)%3)),enc=v=>v.reduce((s,x,j)=>s+x*p[j],0),add=(a,b)=>enc(V[a].map((x,i)=>(x+V[b][i])%3)),neg=a=>add(a,a);
function mul(a,b){let d=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)d[i+j]+=V[a][i]*V[b][j];for(let i=4;i>=3;i--){d[i-2]+=d[i];d[i-3]+=d[i]}return enc(d.slice(0,3).map(x=>x%3))}
function act(x,a){let u=Math.floor(x/27),k=x%27;return 27*add(u,add(mul(a,k),neg(mul(a,a))))+add(k,a)}
const label=new Int16Array(729).fill(-1),os=[];
for(let x=0;x<729;x++){if(label[x]>=0)continue;const o=Array.from({length:9},(_,a)=>act(x,a));if(new Set(o).size!==9)throw Error("orbit");for(const y of o){if(label[y]>=0)throw Error("overlap");label[y]=os.length}os.push(o)}
const n=os.length,idx=(a,b,c)=>(a*n+b)*n+c,bad=new Uint8Array(n**3);if(n!==81)throw Error("orbit count");
for(let x=0;x<729;x++)for(let y=0;y<x;y++){const z=27*neg(add(Math.floor(x/27),Math.floor(y/27)))+neg(add(x%27,y%27)),a=label[x],b=label[y],c=label[z];for(const [i,j,k] of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])bad[idx(i,j,k)]=1}
const single=a=>!bad[idx(a,a,a)],pair=(a,b)=>!bad[idx(a,a,b)]&&!bad[idx(a,b,b)];
const nodes=os.map((_,i)=>i).filter(single);let pairs=0,triples=0;for(const a of nodes)for(const b of nodes){if(b>=a||!pair(a,b))continue;pairs++;for(const c of nodes)if(c<b&&pair(a,c)&&pair(b,c)&&!bad[idx(a,b,c)])triples++}
const counts=Array(13).fill(0);
function visit(s,c){counts[s.length]++;if(s.length===12)return true;for(let i=0;i<=c.length-(12-s.length);i++){const x=c[i],cc=c.slice(i+1).filter(y=>pair(x,y)&&s.every(z=>!bad[idx(x,y,z)]));if(visit([...s,x],cc))return true}return false}
const exists=visit([0],nodes.filter(i=>i!==0&&pair(0,i)));
if(nodes.length!==81||pairs!==2916||triples!==54756||exists)throw Error("unexpected");
return {orbits:n,singles:nodes.length,pairs,triples,exists,counts}
}
console.log(JSON.stringify(verify(),null,2));
