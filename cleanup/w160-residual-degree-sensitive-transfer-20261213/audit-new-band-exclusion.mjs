import {readFileSync} from 'node:fs';
function auditExclusion(pair,sel,origins,graph,baseline){
 const sum=a=>a.reduce((x,y)=>x+y,0n),ck=(x,m)=>{if(!x)throw Error(m)};
 const rows=pair.split("\n").flatMap(l=>{const m=l.match(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/);return m?[{n:BigInt(m[1]),v:[m[2],m[3]].map(z=>z.split(",").map(BigInt))}]:[]});
 const singles=sel.split("\n").flatMap(l=>{const m=l.match(/⟨(\d+), #\[([0-9, ]+)\]⟩/);return m?[{n:BigInt(m[1]),v:m[2].split(",").map(BigInt)}]:[]});
 ck(rows.length===524&&singles.length===485&&origins.length===524,"shape");
 const A=Array.from({length:16},()=>Array(16).fill(0n));for(const [i,j] of graph.edges){ck(i!==j&&A[i][j]===0n,"edge");A[i][j]=A[j][i]=1n}
 const H=rows.map(({n,v},i)=>[{n,v:v[0]},{n,v:v[1]},singles[97*origins[i][1]+origins[i][2]]]);
 const slack=(a,b)=>a.n*b.n-25n*sum(a.v.map((v,i)=>v*sum(b.v.map((w,j)=>A[i][j]*w))));
 const det=M=>{const n=M.length,B=M.map(r=>r.slice());let d=1n,sign=1n;for(let k=0;k<n-1;k++){let p=k;while(p<n&&!B[p][k])p++;if(p===n)return 0n;if(p!==k){[B[p],B[k]]=[B[k],B[p]];sign=-sign}const x=B[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){const u=x*B[i][j]-B[i][k]*B[k][j];ck(u%d===0n,"Bareiss division");B[i][j]=u/d}for(let i=k+1;i<n;i++)B[i][k]=0n;d=x}return sign*B[n-1][n-1]};
 let matrices=0,faces=0,neg=0;const out=[];
 function negative(M){
  matrices++;for(let s=1;s<8;s++){const I=[0,1,2].filter(i=>s&(1<<i)),K=I.map(i=>[...I.map(j=>M[i][j]),-1n]);K.push([...I.map(()=>1n),0n]);const z=det(K);faces++;if(!z)continue;const ns=K[0].map((_,j)=>det(K.map((r,i)=>r.map((x,k)=>k===j?(i===I.length?1n:0n):x))));if(ns.slice(0,-1).every(x=>x*z>0n)&&ns.at(-1)*z<0n){neg++;return {support:s,den:String(z),coords:ns.slice(0,-1).map(String),lambda:String(ns.at(-1))}}}throw Error("old matrix copositive");
 }
 const seen=new Set();for(const ids of baseline.undecided){ck(ids[0]===0&&ids[1]>=baseline.lo&&ids[1]<=baseline.hi&&ids[2]>ids[1]&&ids[2]<524&&!seen.has(ids.join(",")),"scope");seen.add(ids.join(","));const witnesses=[];
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){const q=[a,b,c];witnesses.push(negative(ids.map((i,x)=>ids.map((j,y)=>slack(H[i][q[x]],H[j][q[y]])))))}
 for(let a=0;a<2;a++)for(let b=0;b<2;b++){const q=[0,a,b];witnesses.push(negative(ids.map((i,x)=>ids.map((j,y)=>slack(H[i][q[x]],H[j][q[y]])+slack(H[i][1-q[x]],H[j][1-q[y]])))))}
 out.push({ids,witnesses})}
 ck(matrices===31*seen.size&&neg===matrices,"all excluded");return {parents:seen.size,matrices,faces,neg,out};
}
const [p,s,o,g,b]=process.argv.slice(2).map(x=>readFileSync(x,'utf8'));console.log(JSON.stringify(auditExclusion(p,s,JSON.parse(o),JSON.parse(g),JSON.parse(b)),null,2));
