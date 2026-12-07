import {readFileSync} from 'node:fs';
function verifyFloorTree(packet){
 const {D,b,Q,adj,group,families,tree}=packet,n=16,idx=adj.map((_,i)=>i),ck=(t,s)=>{if(!t)throw Error(s);};
 ck(adj.length===16&&adj.every((a,i)=>Number.isSafeInteger(a)&&a>=0&&a<65536&&!(a>>i&1)&&idx.every(j=>(a>>j&1)===(adj[j]>>i&1))),'loopless graph');
 ck(Number.isSafeInteger(D)&&Number.isSafeInteger(b)&&D>16*b&&b>0&&Number.isSafeInteger(Q)&&Q>0,'capacity scale');
 for(const g of group){ck(g.length===n&&new Set(g).size===n&&g.every(j=>Number.isInteger(j)&&j>=0&&j<n),'permutation');for(const i of idx)for(const j of idx)ck((adj[i]>>j&1)===(adj[g[i]]>>g[j]&1),'automorphism');}
 const NB=idx.map(i=>idx.filter(j=>adj[i]>>j&1));
 for(const Y of families){ck(Y.length===n,'16 corners');for(const i of idx)ck(Y[i].length===n&&Y[i].reduce((u,t)=>u+t,0)===D&&Y[i].every((v,j)=>Number.isSafeInteger(v)&&v>=0&&v<=2*(i===j?D-15*b:b)),'physical half at corner');}
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const tot=a=>a.reduce((s,v)=>s+v,0n),mid=(a,b)=>{const s=tot(a),t=tot(b),c=a.map((v,j)=>t*v+s*b[j]),g=c.reduce(gcd);return c.map(v=>v/g);};
 const cells={leaves:0,splits:0,checks:0,terms:0,depth:0};let hnum=0n,hden=1n;
 function checkNode(t,V,depth){
 cells.depth=Math.max(cells.depth,depth);
 if(t.split){const [i,j]=t.split;ck(t.split.length===2&&i!==j&&idx.includes(i)&&idx.includes(j),'cell subdivision');const m=mid(V[i],V[j]),L=V.slice(),R=V.slice();L[i]=m;R[j]=m;cells.splits++;checkNode(t.left,L,depth+1);checkNode(t.right,R,depth+1);return;}
 ck(Array.isArray(t.terms)&&t.terms.length>0&&t.terms.every(([k,w])=>Number.isSafeInteger(w)&&w>0&&Number.isInteger(k)&&k>=0&&k<families.length*group.length)&&t.terms.reduce((s,[k,w])=>s+w,0)===Q,'fixed probability family');
 const total=V.map(tot),Z=idx.map(()=>idx.map(()=>0n));
 for(const [k,w] of t.terms){const Y=families[Math.floor(k/group.length)],g=group[k%group.length];
 const physical=V.map(row=>idx.map(j=>row.reduce((s,h,c)=>s+h*BigInt(Y[g[c]][g[j]]),0n)));
 for(const i of idx){ck(tot(physical[i])===BigInt(D)*total[i],'midpoint balance');
 for(const j of idx)ck(physical[i][j]>=0n&&physical[i][j]<=2n*(BigInt(b)*total[i]+BigInt(D-16*b)*V[i][j]),'midpoint capacity');}
 const degrees=physical.map(y=>NB.map(neighbours=>neighbours.reduce((s,j)=>s+y[j],0n)));
 for(const i of idx)for(let j=0;j<=i;j++)Z[i][j]+=BigInt(w)*physical[i].reduce((s,h,z)=>s+h*degrees[j][z],0n);
 }
 for(const i of idx)for(let j=0;j<=i;j++){const den=8n*BigInt(Q)*BigInt(D)**2n*total[i]*total[j],num=Z[i][j];ck(50n*num<=den,'energy exceeds target');
 if(num*hden>hnum*den){hnum=num;hden=den;}cells.checks++;}
 cells.leaves++;cells.terms+=t.terms.length;
 }
 checkNode(tree,idx.map(i=>idx.map(j=>BigInt(i===j))),0);
 const g=gcd(hnum,hden);return {...cells,bound:[String(hnum/g),String(hden/g)],floor:[b,D],families:families.length};
}
const data=JSON.parse(readFileSync(new URL('./floor-201-certificate.json',import.meta.url)));
const original=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];
if(JSON.stringify(data.adj)!==JSON.stringify(original))throw Error('incorrect physical graph');
console.log(JSON.stringify(verifyFloorTree(data)));
