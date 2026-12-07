// Proper rectangular-subassembly filtering is optional when generating additional positive templates.
// Input cases: each JSONL line [squareSide, [[k,x,y,w,h],...]]
// Run: node high_minimum_quilt_lifts.mjs file.jsonl [minimum] [maximum] [mode-limit]
import {readFileSync} from "node:fs";
let joinChoice=new Map;
function edgeSystem(side,tiles) {
 const edges=[];
 for(const [,x,y,w,h] of tiles)edges.push([0,x,y,y+h],[0,x+w,y,y+h],[1,y,x,x+w],[1,y+h,x,x+w]);
 const par=edges.map((e,i)=>i);
 function root(i){while(i!==par[i]){par[i]=par[par[i]];i=par[i];}return i;}
 for(let i=0;i<edges.length;i++)for(let j=0;j<i;j++){const [a,c,l,r]=edges[i],[b,d,u,v]=edges[j];if(a===b&&c===d&&(c===0||c===side||(Math.max(l,u)<Math.min(r,v)||(Math.max(l,u)===Math.min(r,v)&&joinChoice.get(a===0?c+","+Math.max(l,u):Math.max(l,u)+","+c)===a))))par[root(i)]=root(j);}
 const roots=[...new Set(edges.map((_,i)=>root(i)))],ids=edges.map((_,i)=>roots.indexOf(root(i))),n=roots.length,eqs=[];
 function eq(items){const row=Array(n).fill(0n);for(const [k,v] of items)row[k]+=BigInt(v);eqs.push(row);}
 function boundary(axis,c){return ids[edges.findIndex(e=>e[0]===axis&&e[1]===c)];}
 return {ids, bound:[boundary(0,0),boundary(1,0),boundary(0,side),boundary(1,side)],coord:roots.map(i=>edges[i][1])};}function allLifts(side,tiles,limit=120,minLabel=35){
 const {ids,bound,coord}=edgeSystem(side,tiles),N=coord.length,T=tiles.length,m=T+4,A=[];
 function gcd(p,q){p=p<0n?-p:p;q=q<0n?-q:q;while(q){let u=p%q;p=q;q=u;}return p;}
 function egcd(a,b){if(b===0n)return [a,1n,0n];const [g,s,t]=egcd(b,a%b);return [g,t,s-(a/b)*t];}
 const cn=coord.map(BigInt),primitive=cn.reduce(gcd,0n),v=cn.map(x=>x/primitive),gauge=Array(N).fill(0n);let g=0n;for(let i=0;i<N&&g!==1n;i++)if(v[i]){const [d,u,w]=egcd(g,v[i]);for(let j=0;j<i;j++)gauge[j]*=u;gauge[i]=w;g=d;}
 if(g!==1n)throw Error('nonprimitive');
 function eq(xs,idx){const row=Array(N+T).fill(0n);for(const [k,val] of xs)row[k]+=BigInt(val);if(idx!==undefined)row[N+idx]=1n;A.push(row);}
 eq([[bound[0],1]]);eq([[bound[1],1]]);eq([[bound[2],1],[bound[3],-1]]);A.push([...gauge,...Array(T).fill(0n)]);
 for(let j=0;j<T;j++){let [l,r,b,u]=ids.slice(4*j,4*j+4);eq([[r,1],[l,-1],[b,1],[u,-1]],j);}
 let q=0,P=[];for(let j=0;j<N&&q<m;j++){let y=q;while(y<m&&!A[y][j])y++;if(y===m)continue;[A[y],A[q]]=[A[q],A[y]];
 for(let i=0;i<m;i++)if(i!==q&&A[i][j]){const a=A[q][j],b=A[i][j];let row=A[i].map((x,k)=>a*x-b*A[q][k]),d=row.reduce(gcd,0n);if(d>1n)row=row.map(x=>x/d);A[i]=row;}P.push(j);q++;}
 if(q!==N)return {status:'multiple free directions',N,rank:q};
 const den=A.map((r,i)=>i<N?Number(r[i]):0),rhs=A.map(row=>row.slice(N).map(Number)),basis=v.map(Number);
 if(rhs.some(row=>row.reduce((z,c)=>z+Math.abs(c),0)>2**47)||den.some(d=>!Number.isSafeInteger(d)))throw Error('integer precision bound');
 const half=Math.floor(T/2), map=new Map, dims=rhs.map((r,i)=>i).filter(i=>Math.abs(den[i])!==1 && rhs[i].some(x=>x));
 const key=(sum,sgn)=>dims.map(i=>{let x=sum[i]*sgn, d=Math.abs(den[i]);return d?((x%d)+d)%d:x;}).join(',');
 function halves(start,count,callback){const b=rhs.map(r=>-r.slice(start,start+count).reduce((z,c)=>z+c,0)),n=2**count;for(let j=0;j<n;j++){let gray=j^(j>>1);if(j){let diff=j&-j,axis=31-Math.clz32(diff),sgn=(diff&gray)?2:-2;for(let i=0;i<m;i++)b[i]+=sgn*rhs[i][start+axis];}callback(gray,b);}}
 halves(0,half,(gray,b)=>{let k=key(b,1);if(!map.has(k))map.set(k,[]);map.get(k).push([gray,b.slice(0,N)]);});
 let signed=0,valid=0,replayed=0,checked=0;const out=new Map,bySide=new Map;
 halves(half,T-half,(gray,b)=>{let list=map.get(key(b,-1));if(!list)return;for(let [m0,a] of list){signed++;const z=a.map((x,i)=>(x+b[i])/den[i]);if(z.some(x=>!Number.isInteger(x)))throw Error('residue');const s0=z[bound[2]],sv=basis[bound[2]],baseLow=Math.ceil((1-s0)/sv),baseHigh=Math.floor((Math.sqrt(T*limit*(limit+1))-s0)/sv);let low=baseLow,high=baseHigh;const intercepts=new Set;for(let i=0;i<T;i++){const l=ids[4*i],r=ids[4*i+1],b=ids[4*i+2],u=ids[4*i+3],scale=basis[r]-basis[l],k0=Math.min(z[r]-z[l],z[u]-z[b]),token=scale+":"+k0;if(intercepts.has(token)){low=1;high=0;break;}intercepts.add(token);low=Math.max(low,Math.ceil((minLabel-k0)/scale));high=Math.min(high,Math.floor((limit-k0)/scale));if(low>high)break;}
 for(let t=low;t<=high;t++){checked++;const S=s0+t*sv;if(S<=0||S%2)continue;let ds=[],mask=0n,area=0,ok=true;for(let i=0;i<T;i++){let [l,r,bt,u]=ids.slice(4*i,4*i+4),x=z[l]+t*basis[l],y=z[bt]+t*basis[bt],w=z[r]-z[l]+t*(basis[r]-basis[l]),h=z[u]-z[bt]+t*(basis[u]-basis[bt]),k=Math.min(w,h);
 if(k<1||k>limit||Math.abs(w-h)!==1||x<0||y<0||x+w>S||y+h>S||mask&(1n<<BigInt(k-1))||ds.some(([,xx,yy,ww,hh])=>x<xx+ww&&xx<x+w&&y<yy+hh&&yy<y+h)){ok=false;break;}
 mask|=1n<<BigInt(k-1);ds.push([k,x,y,w,h]);area+=w*h;}
 if(ok&&area===S*S){valid++;let key=mask.toString(16);if(!out.has(key))out.set(key,[S,ds,[m0,gray,t]]);}
 }}
 });return {status:'rigid modulo scale',N,signed,checked,valid,out,T};
}function quiltModes(s,t,cap=256,minimum=21,maxModes=64){const corners=new Map;for(const [,x,y,w,h] of t)for(const a of [x,x+w])for(const b of [y,y+h]){const k=a+','+b;corners.set(k,(corners.get(k)||0)+1);}let cross=[...corners].filter(v=>v[1]===4).map(v=>v[0]), modes=2**cross.length,seen=new Set,ct=0,flex=0,signed=0,sol=new Map;
 const allModes=[-1,0,modes-1,...Array.from({length:Math.min(modes,maxModes)},(_,j)=>modes<=maxModes?j:Math.imul(j,2654435761)>>>0).map(j=>j%modes)];for(let mode of new Set(allModes)){joinChoice=new Map;if(mode>=0)for(let i=0;i<cross.length;i++)joinChoice.set(cross[i],(mode>>i)&1);const key=edgeSystem(s,t).ids.join(',');if(seen.has(key))continue;seen.add(key);let rr=allLifts(s,t,cap,minimum);ct++;if(!rr.out){flex++;continue;}signed+=rr.signed;for(const [h,[n,ls,cert]] of rr.out)if(!sol.has(h))sol.set(h,[n,ls,mode,...cert]);}
 return {ct,flex,cross:cross.length,signed,sol};}
const [file,lo='35',hi='120',mode='64']=process.argv.slice(2),seen=new Set;
const lines=readFileSync(file,'utf8').trim().split(/\r?\n/);
for(let i=0;i<lines.length;i++){const [S,t]=JSON.parse(lines[i]);const r=quiltModes(S,t,Number(hi),Number(lo),Number(mode));for(const [h,[s,tiles,m,...cert]] of r.sol){if(seen.has(h))continue;seen.add(h);console.log(JSON.stringify([h,s,i,m,cert,tiles]));}}
