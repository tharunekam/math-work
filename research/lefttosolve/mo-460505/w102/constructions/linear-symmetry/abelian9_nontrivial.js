function verify(){
const basis=[[0,0],[0,1],[0,2],[1,0],[1,1],[1,2],[2,0]], N=2187,pow=[1,3,9,27,81,243,729];
const V=Array.from({length:N},(_,i)=>pow.map(p=>Math.floor(i/p)%3));
const enc=v=>v.reduce((s,x,j)=>s+x*pow[j],0);
const norm=V.map(v=>v.find(x=>x)!==2?enc(v):enc(v.map(x=>2*x%3)));
const points=Array.from({length:N-1},(_,j)=>j+1).filter(i=>norm[i]===i);
const next=axis=>basis.map(([a,b])=>basis.findIndex(([c,d])=>c===a+(axis===0?1:0)&&d===b+(axis===1?1:0)));
const shift=axis=>{const n=next(axis);return V.map(v=>norm[enc(v.map((x,j)=>(x+(n[j]<0?0:v[n[j]]))%3))])};
const X=shift(0),Y=shift(1), maps=[X,Y,X.map((_,i)=>X[Y[i]]),X.map((_,i)=>X[Y[Y[i]]])];
const labels=new Int16Array(N).fill(-1),os=[];
for(const x of points){if(labels[x]>=0)continue;const o=new Set();let a=x;for(let i=0;i<3;i++){let b=a;for(let j=0;j<3;j++){o.add(b);b=Y[b]}a=X[a]}const list=[...o];for(const y of list){if(labels[y]>=0)throw Error("overlap");labels[y]=os.length}os.push(list)}
const n=os.length,idx=(a,b,c)=>(a*n+b)*n+c,bad=new Uint8Array(n**3);
for(let j=0;j<points.length;j++){const x=points[j],a=labels[x];for(let k=0;k<j;k++){const y=points[k],b=labels[y];
for(const sign of [1,2]){const z=norm[enc(V[x].map((v,i)=>(v+sign*V[y][i])%3))],c=labels[z];if(c<0)throw Error("label");for(const [u,v,w] of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])bad[idx(u,v,w)]=1}}}
const single=a=>!bad[idx(a,a,a)],pair=(a,b)=>!bad[idx(a,a,b)]&&!bad[idx(a,b,b)];
function ok(s){for(let i=0;i<s.length;i++){if(!single(s[i]))return false;for(let j=0;j<i;j++){if(!pair(s[i],s[j]))return false;for(let k=0;k<j;k++)if(bad[idx(s[i],s[j],s[k])])return false}}return true}
const hist={};for(const o of os)hist[o.length]=(hist[o.length]||0)+1;
const hosts=maps.map(m=>[...new Set(points.filter(i=>m[i]===i).map(i=>labels[i]))]);
const common=hosts[0].filter(x=>hosts.every(h=>h.includes(x)));if(common.length!==1)throw Error("common");
const L=common[0],choices=hosts.map(H=>H.filter(i=>i!==L&&os[i].length===3&&ok([L,i])));
const rosters=[];for(const a of choices[0])for(const b of choices[1])for(const c of choices[2])for(const d of choices[3])if(ok([L,a,b,c,d]))rosters.push([L,a,b,c,d]);
const free=os.map((o,i)=>o.length===9&&ok([L,i])?i:-1).filter(i=>i>=0);
if(hist[1]!==1||hist[3]!==16||hist[9]!==116||rosters.length!==81||free.length!==63)throw Error("domain");
const counts=Array(12).fill(0),initHist={};let tested=0;
for(const r of rosters){
 const cand=free.filter(i=>ok([...r,i]));initHist[cand.length]=(initHist[cand.length]||0)+1;
 const allowed=Array.from({length:n},()=>new Uint8Array(n));
 for(const x of cand)for(const y of cand)if(x!==y&&pair(x,y)&&r.every(z=>!bad[idx(x,y,z)]))allowed[x][y]=1;
 function visit(s,c){counts[s.length]++;if(s.length===11)return true;for(let i=0;i<=c.length-(11-s.length);i++){const x=c[i];const cc=c.slice(i+1).filter(y=>allowed[x][y]&&s.every(z=>!bad[idx(x,y,z)]));if(visit([...s,x],cc))return true}return false}
 if(visit([],cand))throw Error("survivor");tested++;
}
return {hist,rosters:rosters.length,free:free.length,initHist,tested,counts,total:counts.reduce((a,b)=>a+b,0)}
}
console.log(JSON.stringify(verify(),null,2));
