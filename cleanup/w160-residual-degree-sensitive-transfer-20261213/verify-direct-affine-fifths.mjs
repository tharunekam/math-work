import {readFileSync} from 'node:fs';
function search(pair,graph,fifth){
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),p:a.split(",").map((x,i)=>BigInt(x)+BigInt(b.split(",")[i]))}));
 if(rows.length!==524)throw Error("rows");
 const N=65536,adj=Array(16).fill(0);for(const [i,j] of graph.edges){adj[i]|=1<<j;adj[j]|=1<<i}
 const sum=a=>a.reduce((x,y)=>x+y,0n),cross=(a,b)=>sum(graph.edges.map(([i,j])=>a[i]*b[j]+a[j]*b[i]));
 const cop=M=>{for(let i=0;i<3;i++)if(M[i][i]<0n)return false;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(M[i][j]<0n&&M[i][j]**2n>M[i][i]*M[j][j])return false;for(let i=0;i<3;i++){let j=(i+1)%3,k=(i+2)%3;if(M[i][j]<0n&&M[i][k]<0n){let a=M[i][i],p=-M[i][j],q=-M[i][k],P=a*M[j][j]-p*p,Q=a*M[k][k]-q*q,T=p*q-a*M[j][k];return T<=0n||T*T<=P*Q}}return true};
 const units=[[[2,0,0],[1,1,0],[1,0,1]],[[1,1,0],[0,2,0],[0,1,1]],[[1,0,1],[0,1,1],[0,0,2]],[[1,1,0],[0,1,1],[1,0,1]]];
 let mats=[[[1,0,0],[0,1,0],[0,0,1]]];for(let k=0;k<5;k++)mats=mats.flatMap(A=>units.map(B=>B.map(row=>[0,1,2].map(j=>row.reduce((s,x,i)=>s+x*A[i][j],0)))));
 const weights=[];for(let s=2;s<=10;s++)for(let a=1;a<s;a++)weights.push([a,s-a]);
 let targets=0,ranked=0,exact=0,completeFourth=0;const results=[];
 for(const t of fifth.results){
 const existing=new Set(t.pieces.map(p=>p.q)),pieces=[],r=t.ids.map(i=>rows[i]),D0=2n*r.reduce((a,b)=>a*b.n,1n),D=32n*D0,C0=r.map(v=>v.p.map(x=>x*(D0/v.n)));
 for(let q=4*t.q4;q<4*t.q4+4;q++){if(existing.has(q))continue;targets++;
 const C=mats[q].map(v=>Array.from({length:16},(_,j)=>sum(v.map((a,i)=>BigInt(a)*C0[i][j]))));
 const cf=C.map(c=>c.map(x=>Number(x)/Number(D))),mid=Array.from({length:16},(_,i)=>(cf[0][i]+cf[1][i]+cf[2][i])/3);
 const z=cf.map(()=>new Float64Array(N)),sz=new Float64Array(N),en=new Float64Array(N),cands=[];
 for(let mask=1;mask<N;mask++){let bit=mask&-mask,i=31-Math.clz32(bit),m=mask^bit;for(let j=0;j<3;j++)z[j][mask]=z[j][m]+cf[j][i];sz[mask]=sz[m]+mid[i];let e=0;for(let bits=m&adj[i];bits;bits&=bits-1)e+=mid[31-Math.clz32(bits&-bits)];en[mask]=en[m]+mid[i]*e}
 for(let mask=0;mask<N;mask++){if(z.some(a=>a[mask]>.500000000001))continue;
 for(let bits=(N-1)^mask;bits;bits&=bits-1){let i=31-Math.clz32(bits&-bits);if(cf.some((a,j)=>z[j][mask]+a[i]<.499999999999))continue;
 let e=0;for(let m=mask&adj[i];m;m&=m-1)e+=mid[31-Math.clz32(m&-m)];cands.push([en[mask]+(.5-sz[mask])*e,mask,i])}}
 ranked+=cands.length;cands.sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
 for(const [_,mask,pivot] of cands.slice(0,128)){
 exact++;const H=C.map(c=>{let h=c.map((x,i)=>mask&(1<<i)?x:0n);h[pivot]=D/2n-sum(h);return h});
 if(H.some((h,j)=>h.some((v,i)=>v<0n||v>C[j][i])))continue;
 const O=H.map((h,j)=>h.map((v,i)=>C[j][i]-v)),M=H.map(a=>H.map(b=>D*D-25n*cross(a,b))),P=O.map(a=>O.map(b=>D*D-25n*cross(a,b)));
 let mode=null;if(cop(M))mode=[1,0];else if(cop(P))mode=[0,1];else for(let [a,b] of weights){if(cop(M.map((r,i)=>r.map((v,j)=>BigInt(a)*v+BigInt(b)*P[i][j])))){mode=[a,b];break}}
 if(mode){pieces.push({q,mask,pivot,mode});break}
 }
 }
 if(existing.size+pieces.length===4&&existing.size<4)completeFourth++;
 if(pieces.length)results.push({ids:t.ids,q4:t.q4,pieces});
 }
 return {targets,ranked,exact,certified:results.reduce((s,t)=>s+t.pieces.length,0),completeFourth,results};
}
function audit(pair,graph,fifth,out){
 const ck=(b,m)=>{if(!b)throw Error(m)},sum=a=>a.reduce((s,x)=>s+x,0n),det=A=>A.length?sum(A[0].map((x,j)=>(j%2?-1n:1n)*x*det(A.slice(1).map(r=>r.filter((_,i)=>i!==j))))):1n;
 const rows=pair.split("\n").flatMap(line=>{let m=line.match(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/);return m?[{n:BigInt(m[1]),c:m[2].split(",").map((x,i)=>BigInt(x)+BigInt(m[3].split(",")[i]))}]:[]});ck(rows.length===524,"rows");
 const parents=new Map(fifth.results.map(t=>[t.ids.join()+":"+t.q4,new Set(t.pieces.map(p=>p.q))]));let faces=0,vertices=0,certified=0,completeFourth=0,stationary=0;
 for(const t of out.results){let k=t.ids.join()+":"+t.q4,s=parents.get(k);ck(s,"parent");let was=s.size;const r=t.ids.map(i=>rows[i]),base=2n*r.reduce((a,b)=>a*b.n,1n),D=base*32n;
 for(const {q,mask,pivot,mode} of t.pieces){ck(Number.isInteger(q)&&Math.floor(q/4)===t.q4&&!s.has(q),"new region");s.add(q);ck(Number.isInteger(mask)&&mask>=0&&mask<65536&&Number.isInteger(pivot)&&pivot>=0&&pivot<16&&!(mask&(1<<pivot)),"mask/pivot");ck(mode.length===2&&mode.every(x=>Number.isInteger(x)&&x>=0)&&mode.some(x=>x>0),"weights");
 let V=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]];for(let l=4;l>=0;l--){let [a,b,c]=V,ab=a.map((x,j)=>x+b[j]),ac=a.map((x,j)=>x+c[j]),bc=b.map((x,j)=>x+c[j]),tw=x=>x.map(v=>2n*v);V=[[tw(a),ab,ac],[ab,tw(b),bc],[ac,bc,tw(c)],[ab,bc,ac]][Math.floor(q/4**l)%4]}
 let H=[],O=[];for(let v of V){let c=Array.from({length:16},(_,j)=>sum(v.map((x,i)=>x*r[i].c[j]*(base/r[i].n))));let h=c.map((x,i)=>mask&(1<<i)?x:0n);h[pivot]=D/2n-sum(h);ck(sum(c)===D&&2n*sum(h)===D&&h.every((x,i)=>x>=0n&&x<=c[i]),"feasibility");H.push(h);O.push(c.map((x,i)=>x-h[i]));vertices++}
 const slack=(a,b)=>D*D-25n*sum(graph.edges.flatMap(([i,j])=>[a[i]*b[j],a[j]*b[i]]));
 const M=H.map((h,i)=>H.map((g,j)=>BigInt(mode[0])*slack(h,g)+BigInt(mode[1])*slack(O[i],O[j])));
 for(let m=1;m<8;m++){let I=[0,1,2].filter(i=>m&(1<<i)),A=I.map(i=>[...I.map(j=>M[i][j]),-1n]);A.push([...I.map(()=>1n),0n]);let d=det(A);faces++;if(!d)continue;let ns=A[0].map((_,j)=>det(A.map((r,i)=>r.map((x,k)=>k===j?(i===I.length?1n:0n):x))));if(ns.slice(0,-1).every(x=>x*d>0n)){stationary++;ck(ns.at(-1)*d>=0n,"negative stationary face")}}
 certified++;
 }
 if(was<4&&s.size===4)completeFourth++;
 }
 ck(certified===out.certified&&completeFourth===out.completeFourth,"counts");return {certified,completeFourth,vertices,faces,stationary};
}
const [p,g,f]=process.argv.slice(2).map(x=>readFileSync(x,'utf8'));const graph=JSON.parse(g),fifth=JSON.parse(f),out=search(p,graph,fifth);console.log(JSON.stringify({out,audit:audit(p,graph,fifth,out)},null,2));
