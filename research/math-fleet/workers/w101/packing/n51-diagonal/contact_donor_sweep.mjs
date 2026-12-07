// Enumerate integral distinct-oblong rectangular dissections for fixed edge contacts.
// Run: node contact_donor_sweep.mjs donor-seeds.jsonl [max-parent] > donor-witnesses.jsonl
// Input: one [original parent k, lower-label bitmask in hex, [[k,x,y,w,h],...]] per line.
// Every output can be validated without the matrix solver by a unit-cell occupancy check.
import { readFileSync } from "node:fs";
function edgeSystem(side,tiles) {
 const edges=[];
 for(const [,x,y,w,h] of tiles)edges.push([0,x,y,y+h],[0,x+w,y,y+h],[1,y,x,x+w],[1,y+h,x,x+w]);
 const par=edges.map((e,i)=>i);
 function root(i){while(i!==par[i]){par[i]=par[par[i]];i=par[i];}return i;}
 for(let i=0;i<edges.length;i++)for(let j=0;j<i;j++){const [a,c,l,r]=edges[i],[b,d,u,v]=edges[j];if(a===b&&c===d&&(c===0||c===(a===0?side:side+1)||Math.max(l,u)<Math.min(r,v)))par[root(i)]=root(j);}
 const roots=[...new Set(edges.map((_,i)=>root(i)))],ids=edges.map((_,i)=>roots.indexOf(root(i))),n=roots.length,eqs=[];
 function eq(items){const row=Array(n).fill(0n);for(const [k,v] of items)row[k]+=BigInt(v);eqs.push(row);}
 function boundary(axis,c){return ids[edges.findIndex(e=>e[0]===axis&&e[1]===c)];}
 return {ids, bound:[boundary(0,0),boundary(1,0),boundary(0,side),boundary(1,side+1)],coord:roots.map(i=>edges[i][1])};}function reorientTopology(side,tiles,limit=256){
 const {ids,bound,coord}=edgeSystem(side,tiles),n=coord.length,T=tiles.length,m=T+3;
 const A=[]; function mk(xs,e){const r=Array(n+T+1).fill(0n);for(const [q,z] of xs)r[q]+=BigInt(z);if(e!==undefined)r[n+e]=1n;A.push(r);}
 mk([[bound[0],1]]);mk([[bound[1],1]]);mk([[bound[2],1],[bound[3],-1]],T);
 for(let i=0;i<T;i++){const [l,r,b,t]=ids.slice(4*i,4*i+4);mk([[l,-1],[r,1],[b,1],[t,-1]],i);}
 const gcd=(aa,bb)=>{let a=aa<0n?-aa:aa,b=bb<0n?-bb:bb;while(b){let t=a%b;a=b;b=t;}return a;};
 let q=0,piv=[];for(let j=0;j<n&&q<m;j++){let y=q;while(y<m&&!A[y][j])y++;if(y===m)continue;[A[y],A[q]]=[A[q],A[y]];
 for(let i=0;i<m;i++)if(i!==q&&A[i][j]){const a=A[q][j],b=A[i][j];let row=A[i].map((x,k)=>a*x-b*A[q][k]),g=row.reduce(gcd,0n);if(g>1n)row=row.map(x=>x/g);A[i]=row;}piv.push(j);q++;}
 if(q!==n)return {status:'flex',rank:q,n,tiles:T};
 const common=A.slice(0,n).reduce((d,r,i)=>{let p=r[i];if(p<0n)p=-p;return d*p/gcd(d,p)},1n),D=Number(common);
 const rhs=A.map((r,i)=>r.slice(n).map(a=>Number(i<n?a*(common/r[i]):a)));const v=rhs.map(r=>-r.reduce((x,a)=>x+a,0));
 if(!Number.isSafeInteger(D)||rhs.some(r=>r.reduce((a,b)=>a+Math.abs(b),0)>2**47))throw Error('precision');
 let previous=0,total=2**T,geometric=0,integral=0;const out=new Map;
 for(let t=0;t<total;t++){if(t){const gray=t^(t>>1),diff=gray^previous,axis=31-Math.clz32(diff),sign=(gray&diff)?2:-2;for(let i=0;i<m;i++)v[i]+=sign*rhs[i][axis];previous=gray;}
 const S=v[bound[2]]/D;if(S<=0||S>limit||v.some((x,i)=>i<n?x%D!==0||x<0||x>v[bound[3]]:x!==0))continue;integral++;
 let ls=[],seen=0n,area=0,ok=true;for(let a=0;a<T;a++){const l=ids[4*a],r=ids[4*a+1],b=ids[4*a+2],u=ids[4*a+3],x=v[l]/D,y=v[b]/D,w=(v[r]-v[l])/D,h=(v[u]-v[b])/D,k=Math.min(w,h);
 if(x+w>S||y+h>S+1||k<1||k>=S||k>limit||Math.abs(w-h)!==1||seen&(1n<<BigInt(k-1))||ls.some(([,xx,yy,ww,hh])=>x<xx+ww&&xx<x+w&&y<yy+hh&&yy<y+h)){ok=false;break;}seen|=1n<<BigInt(k-1);ls.push([k,x,y,w,h]);area+=w*h;}
 if(ok&&area===S*(S+1)){geometric++;let key=S+":"+seen.toString(16);if(!out.has(key))out.set(key,[S,ls]);}}
 return {status:'rigid',total,geometric,integral,out};
}
const limit=Number(process.argv[3]||256), seen=new Set();
for (const line of readFileSync(process.argv[2],"utf8").trim().split(/\r?\n/)) {
 const [k,mask,tiles]=JSON.parse(line);
 if(tiles.length>17)continue;
 const result=reorientTopology(k,tiles,limit);
 if(result.status!=="rigid")continue;
 if(k<=limit&&!result.out.has(k+":"+mask))throw Error("original input failed "+k+":"+mask);
 for(const [id, [parent, candidate]] of result.out) {
  if(seen.has(id))continue;seen.add(id);
  console.log(JSON.stringify([id,candidate]));
 }
}
