// Exact three-choice triangle census and independent stationary-face check.
import {readFileSync} from 'node:fs';
function census(pair,sel,origins,graph){
 const N=524,H=3*N,sum=a=>a.reduce((s,x)=>s+x,0n),assert=(x,m)=>{if(!x)throw Error(m)};
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),v:[a,b].map(z=>z.split(",").map(x=>BigInt(x.trim())))}));
 const singles=[...sel.matchAll(/⟨(\d+), #\[([0-9, ]+)\]⟩/g)].map(([_,n,a])=>({n:BigInt(n),v:a.split(",").map(x=>BigInt(x.trim()))}));
 assert(rows.length===N&&singles.length===485&&origins.length===N&&graph.edges.length===41,"shape");
 const hs=[];let distinct=0;
 for(let i=0;i<N;i++){
   const {n,v}=rows[i],o=origins[i],t=singles[97*o[1]+o[2]];
   assert(t&&t.n>0n&&t.v.length===16,"single");
   let m=0;
   for(let j=0;j<16;j++){const w=v[0][j]+v[1][j];assert(w*t.n>=t.v[j]*n,"capacity "+i);if(w>0n)m|=1<<j}
   assert(m===o[0],"origin mask");
   if(!v.some(a=>a.every((x,j)=>x*t.n===t.v[j]*n)))distinct++;
   for(const h of [{n,v:v[0]},{n,v:v[1]},t]){
     assert(h.n>0n&&h.v.length===16&&h.v.every(x=>x>=0n)&&2n*sum(h.v)===h.n,"mass");
     const d=Array(16).fill(0n);for(const [a,b] of graph.edges){d[a]+=h.v[b];d[b]+=h.v[a]}
     hs.push({...h,d,u:h.n*h.n-25n*sum(h.v.map((x,j)=>x*d[j]))});
   }
   assert(hs[3*i+2].u>=0n,"single energy");
 }
 const c=Array(H*H),ok=new Uint8Array(H*H),pos=new Uint8Array(H*H);
 let positive=0;
 for(let i=0;i<H;i++)for(let j=i+1;j<H;j++){
   const x=hs[i],y=hs[j];if(x.u<0n||y.u<0n)continue;
   const z=25n*sum(x.d.map((v,k)=>v*y.v[k]))-x.n*y.n;
   if(z>0n&&z*z>x.u*y.u)continue;
   ok[i*H+j]=ok[j*H+i]=1;
   if(z>0n){pos[i*H+j]=pos[j*H+i]=1;positive++}
   c[i*H+j]=c[j*H+i]=z;
 }
 const edge=new Uint8Array(N*N);
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
   let e=0;for(let a=0;a<3;a++)for(let b=0;b<3;b++)if(ok[(3*i+a)*H+3*j+b]){e|=1;if(a<2&&b<2)e|=2}
   edge[i*N+j]=e
 }
 function triple(i,j,k){
   let ij=i*H+j,ik=i*H+k,jk=j*H+k;
   if(!ok[ij]||!ok[ik]||!ok[jk])return false;
   if(pos[ij]+pos[ik]+pos[jk]<=1)return true;
   if(!pos[ij])[i,k]=[k,i];else if(!pos[ik])[i,j]=[j,i];
   ij=i*H+j;ik=i*H+k;jk=j*H+k;
   const a=hs[i].u,p=c[ij],q=c[ik],r=c[jk];
   assert(a>0n&&p>0n&&q>0n,"pivot");
   const T=a*r+p*q;if(T<=0n)return true;
   return T*T<=(a*hs[j].u-p*p)*(a*hs[k].u-q*q)
 }
 function det(M){if(M.length===0)return 1n;if(M.length===1)return M[0][0];return sum(M[0].map((x,j)=>(j%2?-1n:1n)*x*det(M.slice(1).map(r=>r.filter((_,k)=>k!==j)))))}
 function independent(ids){
   const n=ids.length;let M=ids.map(i=>ids.map(j=>hs[i].n*hs[j].n-25n*sum(graph.edges.map(([a,b])=>hs[i].v[a]*hs[j].v[b]+hs[i].v[b]*hs[j].v[a]))));
   for(let bits=1;bits<(1<<n);bits++){
     const I=Array.from({length:n},(_,i)=>i).filter(i=>bits>>i&1),m=I.length;
     const K=I.map(i=>[...I.map(j=>M[i][j]),-1n]);K.push([...I.map(()=>1n),0n]);
     const D=det(K);if(D===0n)continue;
     const num=j=>det(K.map((r,i)=>r.map((x,k)=>k===j?(i===m?1n:0n):x)));
     if(I.every((_,j)=>num(j)*D>0n)&&num(m)*D<0n)return false;
   }return true
 }
 function find(i,j,k,limit,requireSingle){
   for(let a=0;a<limit;a++)for(let b=0;b<limit;b++){
     let x=3*i+a,y=3*j+b;if(!ok[x*H+y])continue;
     for(let d=0;d<limit;d++){if(requireSingle&&a!==2&&b!==2&&d!==2)continue;let z=3*k+d;if(triple(x,y,z))return [x,y,z]}
   }return null
 }
 let total=0,old=0,extra=0,oldEdge=0,newEdge=0,checked=0,example=null,negative=null;
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(let k=j+1;k<N;k++){
   total++;let e=edge[i*N+j]&edge[i*N+k]&edge[j*N+k];if(!(e&1))continue;newEdge++;
   let w=null;if(e&2){oldEdge++;w=find(i,j,k,2,false)}
   if(w){old++;continue}
   w=find(i,j,k,3,true);if(!w)continue;
   extra++;
   if(extra===1||extra%997===0){assert(independent(w),"KKT disagreement");checked++}
   if(!example){example={centers:[i,j,k],halves:w.map(x=>x%3),slacks:w.map(x=>hs[x].u.toString()),cross:[[w[0],w[1]],[w[0],w[2]],[w[1],w[2]]].map(([x,y])=>c[x*H+y].toString())}}
 }
 assert(total===23842524&&old===13297840&&oldEdge===14543677,"baseline "+old+" "+oldEdge);
 return {centers:N,distinctAddedAtCenters:distinct,total,oldEdge,newEdge,old,extra,covered:old+extra,independentKKTChecks:checked,positiveCompatiblePairs:positive,example};
}
console.log(JSON.stringify(census(readFileSync(process.argv[2],'utf8'),readFileSync(process.argv[3],'utf8'),JSON.parse(readFileSync(process.argv[4],'utf8')),JSON.parse(readFileSync(process.argv[5],'utf8'))),null,2));
