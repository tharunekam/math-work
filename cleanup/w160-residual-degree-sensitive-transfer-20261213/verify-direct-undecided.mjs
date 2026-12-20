import {readFileSync} from 'node:fs';
function compute(pair,graph,old,start=0,end=100) {
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),p:a.split(",").map((x,i)=>BigInt(x)+BigInt(b.split(",")[i]))}));
 const ck=(b,m)=>{if(!b)throw Error(m)},sum=a=>a.reduce((x,y)=>x+y,0n);ck(rows.length===524&&rows.every(x=>x.p.length===16&&sum(x.p)===x.n),"input rows");ck(old.undecided.length===405,"target set");
 const adj=Array(16).fill(0);for(const [i,j] of graph.edges){adj[i]|=1<<j;adj[j]|=1<<i}
 const cop=M=>{for(let i=0;i<3;i++)if(M[i][i]<0n)return false;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(M[i][j]<0n&&M[i][j]**2n>M[i][i]*M[j][j])return false;for(let i=0;i<3;i++){let j=(i+1)%3,k=(i+2)%3;if(M[i][j]<0n&&M[i][k]<0n){let a=M[i][i],p=-M[i][j],q=-M[i][k],P=a*M[j][j]-p*p,Q=a*M[k][k]-q*q,T=p*q-a*M[j][k];return T<=0n||T*T<=P*Q}}return true};
 const det=A=>A.length?sum(A[0].map((x,j)=>(j%2?-1n:1n)*x*det(A.slice(1).map(r=>r.filter((_,i)=>i!==j))))):1n;
 let ranked=0,exact=0,faces=0,stationary=0,vertices=0,regions=0;
 const result=[],weights=[];for(let s=2;s<=10;s++)for(let a=1;a<s;a++)weights.push([a,s-a]);
 function audit(C,D,w) {
   const {mask,pivot,mode}=w;const H=C.map(c=>{const h=c.map((v,i)=>mask&(1<<i)?v:0n);h[pivot]=D/2n-sum(h);ck(sum(c)===D&&sum(h)*2n===D&&h.every((v,i)=>v>=0n&&v<=c[i]),"feasible");vertices++;return h});
   const O=H.map((h,j)=>h.map((v,i)=>C[j][i]-v)),slack=(a,b)=>D*D-25n*sum(graph.edges.flatMap(([i,j])=>[a[i]*b[j],a[j]*b[i]]));
   const M=H.map((h,i)=>H.map((g,j)=>BigInt(mode[0])*slack(h,g)+BigInt(mode[1])*slack(O[i],O[j])));
   for(let m=1;m<8;m++){const I=[0,1,2].filter(i=>m&(1<<i)),A=I.map(i=>[...I.map(j=>M[i][j]),-1n]);A.push([...I.map(()=>1n),0n]);const z=det(A);faces++;if(!z)continue;const ns=A[0].map((_,j)=>det(A.map((r,i)=>r.map((x,k)=>k===j?(i===I.length?1n:0n):x))));if(ns.slice(0,-1).every(x=>x*z>0n)){stationary++;ck(ns.at(-1)*z>=0n,"negative stationary face")}}
 }
 function find(C,D) {
   regions++;const cf=C.map(c=>c.map(x=>Number(x)/Number(D))),mid=Array.from({length:16},(_,i)=>(cf[0][i]+cf[1][i]+cf[2][i])/3),N=65536;
   const z=cf.map(()=>new Float64Array(N)),sz=new Float64Array(N),en=new Float64Array(N),cands=[];
   for(let mask=1;mask<N;mask++){let bit=mask&-mask,i=31-Math.clz32(bit),m=mask^bit;for(let j=0;j<3;j++)z[j][mask]=z[j][m]+cf[j][i];sz[mask]=sz[m]+mid[i];let e=0;for(let bits=m&adj[i];bits;bits&=bits-1)e+=mid[31-Math.clz32(bits&-bits)];en[mask]=en[m]+mid[i]*e}
   for(let mask=0;mask<N;mask++){if(z[0][mask]>.500000000001||z[1][mask]>.500000000001||z[2][mask]>.500000000001)continue;for(let bits=(N-1)^mask;bits;bits&=bits-1){let i=31-Math.clz32(bits&-bits);if(cf[0][i]+z[0][mask]<.499999999999||cf[1][i]+z[1][mask]<.499999999999||cf[2][i]+z[2][mask]<.499999999999)continue;let e=0;for(let m=mask&adj[i];m;m&=m-1)e+=mid[31-Math.clz32(m&-m)];cands.push([en[mask]+(.5-sz[mask])*e,mask,i])}}
   ranked+=cands.length;cands.sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);const cross=(a,b)=>sum(graph.edges.map(([i,j])=>a[i]*b[j]+a[j]*b[i]));
   for(const [_,mask,pivot] of cands.slice(0,128)){exact++;const H=C.map(c=>{let h=c.map((v,i)=>mask&(1<<i)?v:0n);h[pivot]=D/2n-sum(h);return h});if(H.some((h,j)=>h.some((v,i)=>v<0n||v>C[j][i])))continue;const O=H.map((h,j)=>h.map((v,i)=>C[j][i]-v)),M=H.map(a=>H.map(b=>D*D-25n*cross(a,b))),P=O.map(a=>O.map(b=>D*D-25n*cross(a,b)));let mode=null;if(cop(M))mode=[1,0];else if(cop(P))mode=[0,1];else for(const [a,b] of weights){if(cop(M.map((rr,i)=>rr.map((v,j)=>BigInt(a)*v+BigInt(b)*P[i][j])))){mode=[a,b];break}}if(mode){const w={mask,pivot,mode};audit(C,D,w);return w}}
   return null;
 }
 function tree(C,D,d){const w=find(C,D);if(w)return w;if(d===2)return null;const [a,b,c]=C,tw=x=>x.map(v=>2n*v),plus=(x,y)=>x.map((v,i)=>v+y[i]),ab=plus(a,b),ac=plus(a,c),bc=plus(b,c);return [[tw(a),ab,ac],[ab,tw(b),bc],[ac,bc,tw(c)],[ab,bc,ac]].map(X=>tree(X,D*2n,d+1))}
 const complete=t=>t!==null&&(!Array.isArray(t)||t.every(complete));
 for(const ids of old.undecided.slice(start,end)){const rr=ids.map(i=>rows[i]),D=2n*rr.reduce((x,y)=>x*y.n,1n),C=rr.map(v=>v.p.map(x=>x*(D/v.n)));const t=tree(C,D,0);result.push({ids,tree:t,complete:complete(t)})}
 return {start,end,complete:result.filter(x=>x.complete).length,regions,ranked,exact,vertices,faces,stationary,result};
}
const [p,g,o]=process.argv.slice(2,5).map(x=>readFileSync(x,'utf8'));console.log(JSON.stringify(compute(p,JSON.parse(g),JSON.parse(o),Number(process.argv[5]??0),Number(process.argv[6]??100)),null,2));
