import fs from "node:fs";
const read=name=>fs.readFileSync(new URL(name,import.meta.url),"utf8");
const verifyProfile=function(){const low=[0,4,6,7,7,7],high=[0,1,2,3,4,4,5,6,6,7,7,7,7];const m=(n,k)=>!k?0:Math.min(n,k+2),phi=(n,Q)=>Q.reduce((s,k,i)=>s+Math.max(m(n,k),Q[(i+1)%4],Q[(i+3)%4])-k,0),f=(n,k)=>k<=5?low[k]:4*n-k<=12?high[4*n-k]:8;for(let n=7;n<=12;n++){const t=Array(4*n+1).fill(1e3);for(let a=0;a<=n;a++)for(let b=0;b<=n;b++)for(let c=0;c<=n;c++)for(let d=0;d<=n;d++){const q=[a,b,c,d],k=a+b+c+d;t[k]=Math.min(t[k],phi(n,q))}if(t.some((x,k)=>x!==f(n,k)))throw Error("profile "+n)}const ut=Array(33).fill(Infinity);for(let a=0;a<=8;a++)for(let b=0;b<=8;b++)for(let c=0;c<=8;c++)for(let d=0;d<=8;d++){const H=[a,b,c,d],Q=H.map(v=>20-v),bound=phi(20,Q),k=a+b+c+d;ut[k]=Math.min(ut[k],bound);if(Math.min(...H)<=1&&k>=13&&bound<8)throw Error("exception "+H.join());}for(let k=0;k<13;k++)if(ut[k]!==high[k])throw Error("upper profile "+k);return{small_occupations:low,small_complements:high,interior_boundary:8}};
const cylinderWalk=function cylinderWalk(n){
 const mod=x=>(x%n+n)%n;
 function eg(a,b){if(!b)return[a,1,0];const [g,x,y]=eg(b,a%b);return [g,y,x-Math.floor(a/b)*y]}
 const ranks=new Int32Array(n*n).fill(-1), cols=[];
 for(let a=0;a<n;a++)for(let c=0;c<n;c++){const[g,x,y]=eg(a,c),[d,s]=eg(g,n);if(d!==1)continue;ranks[a*n+c]=cols.length;cols.push([a,c,mod(x*s),mod(y*s)])}
 const size=cols.length*n, rot=new Uint32Array(size), ir=new Uint32Array(size),J=new Int32Array(cols.length);
 for(let i=0;i<cols.length;i++){const[a,c,u,v]=cols[i];J[i]=ranks[mod(-c)*n+a];for(let k=0;k<n;k++){const b=mod(k*a-v),d=mod(k*c+u),j=ranks[b*n+d],[,,w,z]=cols[j],t=j*n+mod(-w*a-z*c);rot[i*n+k]=t;ir[t]=i*n+k}}
 const d=new Uint8Array(size),Q=new Uint32Array(size),id=ranks[n]*n;Q[0]=id;d[id]=1;let len=1,D=0;for(let i=0;i<len;i++){const g=Q[i],k=g%n,h=d[g]+1;for(const z of [k===0?g+n-1:g-1,k===n-1?g-n+1:g+1,rot[g],ir[g]])if(!d[z]){d[z]=h;Q[len++]=z;D=Math.max(D,h-1)}}if(len!==size)throw Error("reach "+n);
 const hist=new Uint32Array(D+1),grid=new Uint32Array((D+1)*cols.length);for(let i=0;i<size;i++){const h=d[i]-1;hist[h]++;grid[h*cols.length+Math.floor(i/n)]++}
 const tail=new Int32Array(cols.length).fill(n),prefix=new Int32Array(cols.length);function cut(V){let out=0;for(let i=0;i<cols.length;i++){const k=V[i],right=k?Math.min(n,k+2):0,j=J[i],l=J[J[j]];out+=Math.max(right,V[j],V[l])-k}return out}
 const A=[new Int32Array(cols.length),new Int32Array(cols.length)],B=[new Int32Array(cols.length),new Int32Array(cols.length)];for(let h=0;h<=D;h++)for(let i=0;i<cols.length;i++)B[h%2][i]+=grid[h*cols.length+i];function parity(U,p){let q=0;for(let i=0;i<cols.length;i++){const z=U[p][i],j=J[i],l=J[J[j]];q+=Math.max(0,Math.max(z?Math.min(n/2,z+1):0,U[p][j],U[p][l])-U[1-p][i])}return q}const asc=[],desc=[],pas=[],pds=[];for(let h=0;h<=D;h++){if(h>0){desc[h]=cut(tail);if(n%2===0)pds[h]=parity(B,h%2)}for(let i=0;i<cols.length;i++){const v=grid[h*cols.length+i];tail[i]-=v;prefix[i]+=v;B[h%2][i]-=v;A[h%2][i]+=v}if(h<D){asc[h]=cut(prefix);if(n%2===0)pas[h]=parity(A,h%2)}}
 const peak=hist.indexOf(Math.max(...hist));return{n,D,peak,spheres:[...hist],prefix_external:asc,tail_external:desc,prefix_parity:pas,tail_parity:pds};
};
const terminalBound=function(n,F){const h=new Map,m=x=>(x%n+n)%n,J=([a,c])=>[m(-c),a],all=new Set;for(const[a,b,c,d]of F){const k=[a,c].join();h.set(k,(h.get(k)||0)+1);let v=[a,c];for(let t=0;t<4;t++){all.add(v.join());v=J(v)}}let R=0,c=0,co=0;for(const k of all){const v=k.split(",").map(Number),j=J(v),jm=J(J(j)),z=h.get(k)||0,b=z?Math.min(2,n-z):0,p=h.get(j.join())||0,q=h.get(jm.join())||0;R+=Math.max(b,p-z,q-z);c+=b;co+=z}return[R,c]};
const sourceFiles=[
  "odd-terminal-above-24-549-633.jsonl",
  "odd-terminal-above-24-659-729.jsonl",
  "odd-terminal-above-24-733-823.jsonl",
  "odd-terminal-above-24-833-867.jsonl",
  "odd-terminal-above-24-871-973.jsonl",
  "odd-terminal-above-24-981-993.jsonl",
  "projective-compact-343-529-challenge.jsonl",
  "projective-compact-531-1021-challenge-a.jsonl",
  "projective-compact-531-1021-challenge-b.jsonl",
  "terminal-bulk-203-337-challenge.jsonl",
  "terminal-bulk-3-199.jsonl"
];
const expected=JSON.parse(read("column-cylinder-results.json"));
const hist=new Map(read("../enumeration/signed-sphere-polynomials-2-1024.csv").trim().split("\n").slice(1).map(l=>{const[n,...h]=l.split(",").map(Number);return[n,h]}));
if(JSON.stringify(verifyProfile())!==JSON.stringify(expected.profile))throw Error("profile");
for(const z of expected.all_rank_walks){const row=cylinderWalk(z.n);if(row.spheres.join()!==hist.get(z.n).join())throw Error("archived signed histogram");if(z.n%2){delete row.prefix_parity;delete row.tail_parity}if(JSON.stringify(row)!==JSON.stringify(z))throw Error("radius certificate "+z.n);}
const physical=new Map(sourceFiles.flatMap(f=>read("../enumeration/"+f).trim().split("\n").map(l=>JSON.parse(l))).map(z=>[z.n,z]));
for(const z of expected.terminal_audit){const r=physical.get(z.n),[t,base]=terminalBound(z.n,r.matrices);if(t!==z.t||base!==z.base||t<=z.f||z.f!==hist.get(z.n).at(-1))throw Error("terminal certificate "+z.n);}
console.log("All 97 full original matrix walks, all 285 terminal column certificates and the universal small-complement calculation passed.");
