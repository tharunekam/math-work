// Exact certificate format and interpolation checks follow the W160 direct proof tree.
import fs from "node:fs";
import { pathToFileURL } from "node:url";
function priceByElimination(groups, weights, choices, vertexPools, tables, limit=1200000) {
 const n=groups.length,dim=groups.map(g=>g.states.length),at=[],slot=[];
 for(let g=0;g<n;g++)for(const [k,id] of groups[g].ids.entries()){at[id]=g;slot[id]=k;}
 const features=new Map();for(let i=0;i<choices.length;i++)for(let j=0;j<=i;j++)if(weights[i][j]>1e-12){const a=Math.min(at[i],at[j]),b=Math.max(at[i],at[j]),key=a+','+b;if(!features.has(key))features.set(key,[]);features.get(key).push([i,j,weights[i][j]]);}
 const graph=Array.from({length:n},()=>new Set());for(const key of features.keys()){const [a,b]=key.split(',').map(Number);if(a!==b){graph[a].add(b);graph[b].add(a)}}let pending=new Set(dim.map((_,i)=>i)),work=0;const plan=[];
 while(pending.size){let v=-1,min=Infinity,keep;for(const z of pending){const nbr=[...graph[z]].filter(k=>pending.has(k)),cost=nbr.reduce((s,k)=>s*dim[k],dim[z]);if(cost<min){v=z;min=cost;keep=nbr;}}if(work+min>limit)return null;work+=min;plan.push(v);pending.delete(v);for(const j of keep)for(const k of keep)if(j!==k)graph[j].add(k);}
 const make=(vars,x)=>{const stride={};let size=1;for(let k=vars.length-1;k>=0;k--){stride[vars[k]]=size;size*=dim[vars[k]];}return{vars,stride,x:x??new Float64Array(size),size};};
 let factors=[];for(const [key,terms] of features){const [a,b]=key.split(',').map(Number),f=make(a===b?[a]:[a,b]);for(let ia=0;ia<dim[a];ia++){const end=a===b?1:dim[b];for(let ib=0;ib<end;ib++){let sum=0;for(const [i,j,w]of terms){const x=groups[at[i]].states[at[i]===a?ia:ib][slot[i]],y=groups[at[j]].states[at[j]===a?ia:ib][slot[j]];sum+=w*(i===j?vertexPools[i][x].cost:tables[i][j][x*choices[j]+y]);}f.x[a===b?ia:ia*dim[b]+ib]=sum;}}factors.push(f);}
 const records=[],chosen=Array(n).fill(0);for(const v of plan){const bucket=factors.filter(f=>f.vars.includes(v));factors=factors.filter(f=>!f.vars.includes(v));const scope=[...new Set(bucket.flatMap(f=>f.vars))].filter(k=>k!==v).sort((a,b)=>a-b);const nf=make(scope),arg=new Uint16Array(nf.size),vstr=bucket.map(f=>f.stride[v]),alloc=bucket.map(f=>f.x),base=Array(bucket.length).fill(0);for(let row=0;row<nf.size;row++){for(let k=0;k<scope.length;k++)chosen[scope[k]]=Math.floor(row/nf.stride[scope[k]])%dim[scope[k]];for(let k=0;k<bucket.length;k++){const f=bucket[k];let offset=0;for(const j of f.vars)if(j!==v)offset+=chosen[j]*f.stride[j];base[k]=offset;}
 let best=Infinity,index=0;for(let z=0;z<dim[v];z++){let sum=0;for(let k=0;k<bucket.length;k++)sum+=alloc[k][base[k]+z*vstr[k]];if(sum<best){best=sum;index=z}}arg[row]=index;nf.x[row]=best;}
 records.push([v,scope,nf.stride,arg]);if(scope.length)factors.push(nf);}
 for(let k=records.length-1;k>=0;k--){const [v,scope,stride,arg]=records[k],row=scope.reduce((s,i)=>s+stride[i]*chosen[i],0);chosen[v]=arg[row];}
 const target=Array(choices.length);for(let g=0;g<n;g++)for(const [i,v] of groups[g].ids.entries())target[v]=groups[g].states[chosen[g]][i];return {target,work};
}
function selectorGroups(pools,cross,ds,points,B,broad){const n=ds.length,eligible=points.map((p,i)=>(broad||ds[i]===10&&p.filter(x=>x===3072).length===5&&p.every(x=>x===0||x===3072))&&pools[i].every(h=>h.cost===B)),nb=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)if(eligible[i])for(let j=0;j<i;j++)if(eligible[j]){const m=cross[i][j];let above=false,equal=false,below=false;for(let q=0;q<m.length;q++){if(m[q]<B){below=true;break}if(m[q]===B)equal=true;else above=true;}if(!below&&equal&&above){nb[i].push(j);nb[j].push(i);}}
const used=new Set(),groups=[];for(let k=0;k<n;k++){if(used.has(k))continue;const block=[k];used.add(k);for(let a=0;a<block.length;a++)for(const j of nb[block[a]])if(!used.has(j)){used.add(j);block.push(j);}block.sort((a,b)=>nb[b].length-nb[a].length||a-b);const ids=block,states=[],q=Array(n).fill(-1);let visits=0,overflow=false;function dfs(k){if(broad&&(overflow||++visits>50000||states.length>1800)){overflow=true;return}if(k===ids.length){states.push(ids.map(i=>q[i]));return}const i=ids[k];for(let v=0;v<ds[i];v++){if(nb[i].some(j=>q[j]>=0&&cross[i][j][v*ds[j]+q[j]]!==B))continue;q[i]=v;dfs(k+1);q[i]=-1;}}dfs(0);if(overflow)return null;groups.push({ids,states});}return groups;}
function forcedGroups(p,c,d,x,b){return selectorGroups(p,c,d,x,b,true)??selectorGroups(p,c,d,x,b,false);}
const halfPools=new Map(),halfPairs=new Map();let pairBytes=0;export function policySearch(points,edges,budget,seed,seedPolicies=[]) {
function exactMasses(idx,columns,threshold){
 const n=idx.length, sum=idx.reduce((s,z)=>s+z[0],0),eps=1e-3, x=Array(n).fill(0n), pivots=[];
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){let t=a%b;a=b;b=t;}return a;};
 function clean(r){const g=r.reduce(gcd,0n);return g>1n?r.map(x=>x/g):r;}
 for(let k=0;k<55;k++){const a=idx.map(([w,i])=>columns[i][k]-threshold),v=idx.reduce((s,e,j)=>s+e[0]*a[j],0)/sum;if(Math.abs(v)>eps)continue;let b=clean(a.map(BigInt));
 for(const [p,r]of pivots){if(b[p]===0n)continue;const X=b[p],Y=r[p];b=clean(b.map((t,j)=>t*Y-X*r[j]));}
 let pi=b.findIndex(v=>v!==0n);if(pi>=0){pivots.push([pi,b]);if(pivots.length===n)return null;}}
 const used=new Set(pivots.map(r=>r[0]));for(let i=0;i<n;i++)if(!used.has(i))x[i]=BigInt(Math.max(1,Math.round(idx[i][0]*1e12)));
 for(let j=pivots.length-1;j>=0;j--){const [p,r]=pivots[j],t=r.reduce((s,v,i)=>i===p?s:s+v*x[i],0n),d=r[p],g=gcd(d,t),k=(d<0n?-d:d)/g;for(let i=0;i<n;i++)x[i]*=k;x[p]=-t*(d<0n?-1n:1n)/g;const h=x.reduce(gcd,0n);if(h>1n)for(let i=0;i<n;i++)x[i]/=h;}
 if(x.some(v=>v<=0n))return null;const M=x.reduce((s,v)=>s+v,0n);
 for(let k=0;k<55;k++)if(x.reduce((s,v,i)=>s+v*BigInt(columns[idx[i][1]][k]),0n)>M*BigInt(threshold))return null;
 return x;
}
 const S=15360,B=S*S/25,N=10, E=Array.from({length:N},()=>[]);for(let [a,b]of edges){E[a].push(b);E[b].push(a);}
 function pool(v){const pos=v.reduce((s,x,i)=>x?s|(1<<i):s,0),seen=new Set(),rows=[];let best=Infinity;for(let mask=pos;;mask=(mask-1)&pos){let t=v.map((w,i)=>mask>>i&1?w:0),need=S/2-t.reduce((s,x)=>s+x,0);if(need>=0)for(let i=0;i<10;i++){if(mask>>i&1||v[i]<need)continue;let h=t.slice();h[i]=need;const k=h.join(",");if(seen.has(k))continue;seen.add(k);let g=E.map(adj=>adj.reduce((s,j)=>s+h[j],0)),cost=g.reduce((s,k,i)=>s+k*h[i],0);if(cost<=B*1.5){best=Math.min(best,cost);rows.push({h,g,cost,code:mask+1024*i});}}if(mask===0)break;}return rows.filter(q=>best!==B||q.cost===B);}
 const graphKey=edges.map(e=>e.join(':')).join(';')+'|',vkeys=points.map(p=>graphKey+p.join(','));const P=points.map((p,i)=>{let r=halfPools.get(vkeys[i]);if(!r){r=pool(p);if(halfPools.size>2000)halfPools.clear();halfPools.set(vkeys[i],r)}return r}),ds=P.map(p=>p.length),cross=Array.from({length:N},()=>Array(N)),pairs=[];for(let i=0;i<N;i++)for(let j=0;j<=i;j++){pairs.push([i,j]);if(i===j)continue;const ord=vkeys[i]<vkeys[j],pair=ord?vkeys[i]+';'+vkeys[j]:vkeys[j]+';'+vkeys[i],hist=halfPairs.get(pair);if(hist){[cross[i][j],cross[j][i]]=ord?hist:[hist[1],hist[0]];continue}let a=new Int32Array(ds[i]*ds[j]),b=new Int32Array(a.length);for(let u=0;u<ds[i];u++)for(let v=0;v<ds[j];v++){let sum=0;for(let k=0;k<N;k++)sum+=P[i][u].g[k]*P[j][v].h[k];a[u*ds[j]+v]=b[v*ds[i]+u]=sum;}cross[i][j]=a;cross[j][i]=b;pairBytes+=a.byteLength+b.byteLength;if(pairBytes>24000000){halfPairs.clear();pairBytes=0}halfPairs.set(pair,ord?[a,b]:[b,a]);}
const groups=forcedGroups(P,cross,ds,points,B),emptyGroup=groups.find(g=>!g.states.length);if(emptyGroup){return {edge:emptyGroup.ids.slice(0,2).sort((a,b)=>a-b),best:0,forcedEmpty:emptyGroup.ids};}
 const rand=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296),col=[],states=[],seen=new Set();let weights=Array(55).fill(1/55),warm,edge=[0,1],best=0;
 
 if(seedPolicies.length){
   const memo=points.map(()=>new Map());
   function nearby(position,code){
     const cache=memo[position];
     if(cache.has(code))return cache.get(code);
     const v=points[position],mask=code%1024,pivot=Math.floor(code/1024);
     const old=v.map((x,i)=>(mask>>i)&1?x:0);
     old[pivot]=S/2-old.reduce((a,b)=>a+b,0);
     let jBest=0,value=Infinity;
     for(let j=0;j<P[position].length;j++){
       const row=P[position][j];
       let delta=0;for(let k=0;k<10;k++)delta+=Math.abs(row.h[k]-old[k]);
       if(delta<value){value=delta;jBest=j;if(value===0)break;}
     }
     cache.set(code,jBest);return jBest;
   }
   for(const codes of seedPolicies){
     const ix=codes.map((c,i)=>nearby(i,c));
     for(const g of groups){if(g.ids.length<2)continue;let best=Infinity,choose=g.states[0];for(const v of g.states){let dist=0;for(let a=0;a<g.ids.length;a++){const i=g.ids[a],old=P[i][ix[i]].h,h=P[i][v[a]].h;for(let j=0;j<N;j++)dist+=Math.abs(old[j]-h[j]);}if(dist<best){best=dist;choose=v;}}g.ids.forEach((i,a)=>{ix[i]=choose[a]});}
     const column=pairs.map(([i,j])=>i===j?P[i][ix[i]].cost:cross[i][j][ix[i]*ds[j]+ix[j]]);
     const key=column.join(",");
     if(!seen.has(key)){seen.add(key);col.push(column);states.push(ix);}
   }
 }
 function solve(){const rows=pairs.map((p,i)=>i).filter(k=>col.some(c=>c[k]>B));const m=rows.length,n=col.length;const T=rows.map(k=>Float64Array.from([...col.map(c=>c[k]/B),1]));T.push(Float64Array.from([...Array(n).fill(-1),0]));const basic=rows.map((_,i)=>n+i),free=col.map((_,i)=>i);
 for(let step=0;step<3000;step++){let c=-1;for(let j=0;j<n;j++)if(T[m][j]<-1e-9&&(c<0||T[m][j]<T[m][c]-1e-9||Math.abs(T[m][j]-T[m][c])<=1e-9&&free[j]<free[c]))c=j;
 if(c<0){let primal=Array(n).fill(0),prices=Array(55).fill(0);for(let i=0;i<m;i++)if(basic[i]<n)primal[basic[i]]=T[i][n];for(let j=0;j<n;j++)if(free[j]>=n)prices[rows[free[j]-n]]=Math.max(0,T[m][j]);return {primal,prices,obj:T[m][n]};}
 let r=-1;for(let i=0;i<m;i++)if(T[i][c]>1e-9&&(r<0||T[i][n]/T[i][c]<T[r][n]/T[r][c]-1e-9||Math.abs(T[i][n]/T[i][c]-T[r][n]/T[r][c])<1e-9&&basic[i]<basic[r]))r=i;if(r<0){let q=Array(n).fill(0);q[free[c]]=1;return{primal:q,prices:Array(55).fill(0),obj:2};}
 const inv=1/T[r][c];for(let i=0;i<=m;i++)if(i!==r&&Math.abs(T[i][c])>1e-15){let s=T[i][c]*inv;for(let j=0;j<=n;j++)if(j!==c)T[i][j]-=T[r][j]*s;T[i][c]=-s;}
 for(let j=0;j<=n;j++)if(j!==c)T[r][j]*=inv;T[r][c]=inv;[free[c],basic[r]]=[basic[r],free[c]];}
 return null;}
 for(let t=0;t<budget;t++){const w=Array.from({length:N},()=>Array(N));for(let j=0;j<pairs.length;j++){const [a,b]=pairs[j];w[a][b]=w[b][a]=weights[j]+(t%6===0?.025*rand():0);}
 if(t>0&&t%5===1){const ws=Array.from({length:N},()=>Array(N).fill(0)),wi=weights.map(u=>Math.max(0,Math.round(u*100000)));for(let k=0;k<pairs.length;k++){const[i,j]=pairs[k];ws[i][j]=ws[j][i]=wi[k];}const opt=priceByElimination(groups,ws,ds,P,cross,1600000);if(opt){const a=opt.target,cs=pairs.map(([i,j])=>i===j?P[i][a[i]].cost:cross[i][j][a[i]*ds[j]+a[j]]),key=cs.join(','),total=wi.reduce((a,b)=>a+b,0),gap=cs.reduce((v,c,k)=>v+(c-B)*wi[k],0);if(Number.isSafeInteger(gap)&&gap>0&&total>0){return {edge,best,forcedDual:{weights:wi,work:opt.work,gap,allTight:P.every(rows=>rows.every(y=>y.cost===B))}}}if(!seen.has(key)){seen.add(key);col.push(cs);states.push(a.slice());}warm=a;}}
 for(let run=0;run<6;run++){const q=Array(N).fill(0),choices=[],order=groups.map((g,i)=>i),set=(idx,k)=>{const g=groups[idx];choices[idx]=k;g.ids.forEach((v,i)=>{q[v]=g.states[k][i]});};for(let idx=0;idx<groups.length;idx++){const g=groups[idx];let k=Math.floor(rand()*g.states.length);if(warm&&(run===0||run%3===1&&rand()<.62)){const z=g.states.findIndex(v=>g.ids.every((j,i)=>v[i]===warm[j]));if(z>=0)k=z;}set(idx,k);}
 for(let pass=0;pass<14;pass++){for(let i=order.length-1;i>0;i--){const j=Math.floor(rand()*(i+1));[order[i],order[j]]=[order[j],order[i]];}let changed=false;
 for(const idx of order){const g=groups[idx];let best=Infinity,old=0,ans=choices[idx];const inBlock=Array(N).fill(-1);g.ids.forEach((p,k)=>inBlock[p]=k);const terms=[];for(const [i,j]of pairs){if(w[i][j]<=1e-11)continue;const a=inBlock[i],b=inBlock[j];if(a>=0||b>=0)terms.push([i,j,a,b,w[i][j]]);}
 for(let z=0;z<g.states.length;z++){const state=g.states[z];let obj=0;for(const [i,j,a,b,wgt]of terms){const u=a<0?q[i]:state[a],v=b<0?q[j]:state[b];obj+=wgt*(i===j?P[i][u].cost:cross[i][j][u*ds[j]+v]);}if(z===choices[idx])old=obj;if(obj<best-1e-7){best=obj;ans=z}}
 if(old>best+1e-7){set(idx,ans);changed=true;}}
 if(!changed)break;}
 if(run===0)warm=q.slice();const cs=pairs.map(([i,j])=>i===j?P[i][q[i]].cost:cross[i][j][q[i]*ds[j]+q[j]]),key=cs.join(",");if(!seen.has(key)){seen.add(key);col.push(cs);states.push(q);}}
 let lp=solve();if(!lp)break;best=Math.max(best,lp.obj);if(lp.obj>=1-1e-8){let idx=lp.primal.map((w,i)=>[w,i]).filter(([w])=>w>1e-8);for(let factor of [1e5,1e8,1e11]){let ints=idx.map(([w])=>BigInt(Math.round(w*factor))),mass=ints.reduce((a,b)=>a+b,0n);
 if(mass>0n&&pairs.every((_,k)=>idx.reduce((s,v,i)=>s+ints[i]*BigInt(col[v[1]][k]),0n)<=mass*BigInt(B)))return{policies:idx.flatMap((p,i)=>ints[i]===0n?[]:[[ints[i].toString(),states[p[1]].map((u,j)=>P[j][u].code)]])};}
 const q=exactMasses(idx,col,B);if(q)return {policies:idx.map((p,i)=>[q[i].toString(),states[p[1]].map((u,j)=>P[j][u].code)])};}
 let tot=lp.prices.reduce((a,b)=>a+b,0);weights=tot?lp.prices.map(x=>x/tot):Array(55).fill(1/55);edge=pairs.map((p,i)=>[p,weights[i]]).filter(([v])=>v[0]!==v[1]).sort((a,b)=>b[1]-a[1])[0][0].slice().sort((a,b)=>a-b);}
 return {edge,best};}

function checkLeaf(points,policies,edges){
 const D=15360, bound=D*D/25;
 const M=Array.from({length:10},()=>Array(10).fill(0n));let total=0n;
 if(!Array.isArray(policies)||policies.length===0)throw Error("empty policies");
 for(let [w,codes]of policies){const z=BigInt(w);if(z<=0n||codes.length!==10)throw Error("policy");total+=z;
 const H=points.map((p,i)=>{let s=codes[i];if(!Number.isSafeInteger(s)||s<0||s>=10240)throw Error("code");
 const m=s%1024,pivot=Math.floor(s/1024);if((m>>pivot)&1)throw Error("pivot saturated");
 const h=p.map((x,i)=>((m>>i)&1)?x:0);h[pivot]=D/2-h.reduce((x,y)=>x+y,0);
 if(h.some((x,j)=>!Number.isSafeInteger(x)||x<0||x>p[j])||h.reduce((x,y)=>x+y,0)!==D/2)throw Error("infeasible half");return h;});
 const N=H.map(h=>{const v=Array(10).fill(0);for(const [u,w] of edges){v[u]+=h[w];v[w]+=h[u];}return v;});
 for(let i=0;i<10;i++)for(let j=0;j<=i;j++)M[i][j]+=z*BigInt(N[i].reduce((s,v,k)=>s+v*H[j][k],0));
 }
 for(let i=0;i<10;i++)for(let j=0;j<=i;j++)if(M[i][j]>total*BigInt(bound))throw Error("weighted cross cost");
 return 55;
}



function independent(root,tree,old,poly,tri){
 if(poly.scale!==60)throw Error("normalization");const edges=poly.graphs.find(x=>x.key===poly.target).edges;
 const scale=15360n,bound=scale*scale/25n,result={root,positive_leaves:0,prior_leaves_revalidated:0,new_leaves:0,new_internal_splits:0,policy_rows:0,weighted_cross_checks:0};
 const points=tri.simplices[root].map(i=>poly.vertices[i].map(x=>256n*BigInt(x)));
 function step(vs,node,prior){if(node.policies){if(prior?.children)throw Error("discarded a prior subdivision");if(prior?.policies){if(JSON.stringify(prior.policies)!==JSON.stringify(node.policies))throw Error("altered historical positive leaf");result.prior_leaves_revalidated++;}else result.new_leaves++;
 if(!Array.isArray(node.policies)||!node.policies.length)throw Error("empty certificate");const totals=Array(55).fill(0n);let sum=0n;
 for(const spec of node.policies){if(!Array.isArray(spec)||spec.length!==2||!(typeof spec[0]==="string"&&/^[1-9][0-9]*$/.test(spec[0])||Number.isSafeInteger(spec[0])&&spec[0]>0))throw Error("integer mass");let m=BigInt(spec[0]);sum+=m;const codes=spec[1];if(codes.length!==10)throw Error("endpoint count");let hs=vs.map((v,i)=>{const code=codes[i],j=code>>>10,mask=code%1024;if(!Number.isSafeInteger(code)||code<0||code>=10240||((mask>>j)&1))throw Error("selector");let h=Array(10).fill(0n);for(let l=0;l<10;l++)if(mask>>l&1)h[l]=v[l];h[j]=scale/2n-h.reduce((a,b)=>a+b,0n);if(h.some((w,k)=>w<0n||w>v[k])||h.reduce((a,b)=>a+b,0n)!==scale/2n)throw Error("infeasible half");return h;});
 for(let i=0,at=0;i<10;i++)for(let j=0;j<=i;j++,at++){
 let ordered=0n;for(const [u,w] of edges)ordered+=hs[i][u]*hs[j][w]+hs[i][w]*hs[j][u];totals[at]+=m*ordered;}
 result.policy_rows++;}
 if(totals.some(x=>x>bound*sum))throw Error("weighted cost");result.positive_leaves++;result.weighted_cross_checks+=55;return;}
 if(!node.children||node.children.length!==2||node.edge.length!==2||!node.edge.every(Number.isSafeInteger))throw Error("unresolved region");
 const [i,j]=node.edge;if(!(0<=i&&i<j&&j<10))throw Error("split indices");if(prior?.children&&JSON.stringify(prior.edge)!==JSON.stringify(node.edge))throw Error("altered prior branch");if(!prior?.children)result.new_internal_splits++;
 const mid=vs[i].map((x,k)=>{const t=x+vs[j][k];if(t%2n)throw Error("rounded midpoint");return t/2n;});const l=vs.slice(),r=vs.slice();l[j]=mid;r[i]=mid;step(l,node.children[0],prior?.children?.[0]);step(r,node.children[1],prior?.children?.[1]);}
 if(points.some(v=>v.some(z=>z<0n)||v.reduce((a,b)=>a+b,0n)!==scale))throw Error("normalization");step(points,tree,old);return result;
}

export function searchWithNeighbors(n,initial,rounds,budget,P,T,prior,onPass=()=>{}) {
 const V=T.simplices[n].map(i=>P.vertices[i].map(x=>x*256)),edges=P.graphs.find(g=>g.key===P.target).edges;
 const check=checkLeaf,final=independent,price=policySearch;
 const initialObj=initial||prior;
 let obj=initialObj;
 function children(p,e){const [i,j]=e,m=p[i].map((x,k)=>(x+p[j][k])/2);if(!m.every(Number.isSafeInteger))return null;const l=p.slice(),r=p.slice();l[j]=m;r[i]=m;return[l,r];}
 for(let pass=0;pass<rounds;pass++){
  let seeds=[],todo=[],fresh=0,more=0,query=0;
  function walk(t,p,path){if(t.policies){seeds.push({p,codes:t.policies.map(r=>r[1])});return;}if(!t.children){todo.push({t,p,path});return;}const pts=children(p,t.edge);walk(t.children[0],pts[0],path+"0");walk(t.children[1],pts[1],path+"1");}
  walk(obj,V,"");
  for(const {t,p,path} of todo){
    const close=seeds.map(s=>[s.p.reduce((v,a,i)=>v+a.reduce((l,y,j)=>l+Math.abs(y-p[i][j]),0),0),s]).sort((a,b)=>a[0]-b[0]).slice(0,4).flatMap(r=>r[1].codes);
    const result=price(p,edges,budget,((pass+1)*4381+n+parseInt("1"+path,2))>>>0,close);query++;
    if(result.policies){check(p,result.policies,edges);delete t.pending;delete t.edge;delete t.best;delete t.scaleLimit;t.policies=result.policies;seeds.push({p,codes:result.policies.map(r=>r[1])});fresh++;continue;}
    let e=result.edge;
    if(!children(p,e)||pass%3===2){
      const choices=[];for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){if(!children(p,[i,j]))continue;const length=p[i].reduce((a,b,k)=>a+Math.abs(b-p[j][k]),0);if(length)choices.push([length,i,j]);}
      choices.sort((a,b)=>b[0]-a[0]);if(!choices.length)continue;e=choices[0].slice(1);
    }
    delete t.pending;delete t.best;delete t.scaleLimit;t.edge=e;t.children=[{pending:true,edge:e},{pending:true,edge:e}];more+=2;
  }
  const remaining=todo.length-fresh+more/2, result=remaining===0?final(n,obj,prior,P,T):null;
  onPass({root:n,pass:pass+1,fresh,remaining,queries:query,result});
  if(result)break;
 }
 return obj;
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
 const [root,poly,tri,priorFile,initialFile,output,rounds="5",budget="95"]=process.argv.slice(2);
 if(!output) throw Error("usage: node search-nearby.mjs ROOT polytope.json triangulation.json original-root.json initial-root.json OUTPUT [ROUNDS] [PRICING_BUDGET]");
 const read=p=>JSON.parse(fs.readFileSync(p,"utf8").replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g,'$1"$2"$3'));
 const result=searchWithNeighbors(Number(root),read(initialFile)[root],Number(rounds),Number(budget),JSON.parse(fs.readFileSync(poly)),JSON.parse(fs.readFileSync(tri)),read(priorFile)[root],s=>process.stderr.write(JSON.stringify(s)+"\n"));
 fs.writeFileSync(output,JSON.stringify({[root]:result})+"\n");
}
