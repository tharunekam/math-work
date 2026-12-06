import {readFileSync} from 'node:fs';
const WEIGHTS={"0,-1,-1,-1,-1,-1":[10,16,17,0,0,0,0],"1,-1,-1,-1,-1,-1":[0,0,8,0,1,17,17],"-1,0,-1,-1,-1,-1":[0,9,0,17,17,0,0],"0,1,-1,-1,-1,-1":[0,5,0,13,0,14,11],"1,0,-1,-1,-1,-1":[12,0,0,6,0,17,8],"0,-1,1,-1,-1,-1":[0,6,0,17,0,3,17],"0,-1,-1,1,-1,-1":[4,0,8,14,0,17,0],"0,3,-1,-1,-1,-1":[6,17,0,12,0,0,8],"0,2,-1,-1,-1,-1":[3,9,0,0,14,17,0],"1,3,-1,-1,-1,-1":[8,0,5,1,2,10,17],"2,0,-1,-1,-1,-1":[0,12,0,0,17,14,0],"0,-1,2,-1,-1,-1":[0,14,17,0,12,0,0],"0,-1,-1,2,-1,-1":[0,16,17,0,0,10,0],"0,4,-1,-1,-1,-1":[0,16,3,0,17,7,0],"1,2,-1,-1,-1,-1":[0,0,7,14,5,17,0],"3,0,-1,-1,-1,-1":[9,0,0,17,0,0,17],"0,-1,3,-1,-1,-1":[0,11,17,0,15,0,0],"0,-1,-1,3,-1,-1":[0,3,6,17,0,0,17],"0,5,-1,-1,-1,-1":[6,16,0,0,14,0,7],"4,0,-1,-1,-1,-1":[0,9,0,17,17,0,0],"0,-1,4,-1,-1,-1":[0,16,17,0,3,7,0],"0,-1,-1,4,-1,-1":[7,16,0,13,0,7,0],"5,0,-1,-1,-1,-1":[0,9,0,17,17,0,0],"0,-1,5,-1,-1,-1":[3,16,17,0,0,0,7],"0,-1,-1,5,-1,-1":[0,16,0,17,3,0,7],"1,4,-1,-1,-1,-1":[1,7,1,1,1,17,15],"1,5,-1,-1,-1,-1":[0,7,1,0,1,17,17],"1,-1,0,-1,-1,-1":[11,0,0,0,15,0,17],"-1,0,-1,1,-1,-1":[7,2,17,17,0,0,0],"0,-1,-1,-1,1,-1":[17,2,17,0,7,0,0],"1,-1,3,-1,-1,-1":[1,0,8,0,17,0,17],"-1,0,-1,2,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,2,-1":[5,0,17,0,7,14,0],"1,-1,2,-1,-1,-1":[1,0,8,0,17,17,0],"-1,0,-1,3,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,3,-1":[2,0,17,0,7,0,17],"-1,0,-1,4,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,4,-1":[0,16,17,0,7,3,0],"-1,0,-1,5,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,5,-1":[0,16,17,0,7,0,3],"1,-1,4,-1,-1,-1":[0,7,2,0,0,17,17],"1,-1,5,-1,-1,-1":[0,7,2,0,0,17,17],"1,-1,-1,0,-1,-1":[11,0,0,15,0,17,0],"-1,0,1,-1,-1,-1":[0,0,0,15,17,0,11],"0,-1,-1,-1,-1,1":[3,0,17,7,0,16,0],"1,-1,-1,3,-1,-1":[0,0,17,1,0,8,17],"-1,0,2,-1,-1,-1":[0,0,0,9,17,17,0],"0,-1,-1,-1,-1,2":[0,15,17,7,0,4,0],"1,-1,-1,2,-1,-1":[0,1,17,0,0,17,8],"-1,0,3,-1,-1,-1":[0,0,0,9,17,0,17],"0,-1,-1,-1,-1,3":[0,15,17,7,4,0,0],"-1,0,4,-1,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,-1,4":[0,16,17,7,0,3,0],"-1,0,5,-1,-1,-1":[0,9,0,17,17,0,0],"0,-1,-1,-1,-1,5":[0,16,17,7,0,0,3],"1,-1,-1,4,-1,-1":[0,7,2,0,0,17,17],"1,-1,-1,5,-1,-1":[1,7,0,0,1,17,17],"1,-1,-1,-1,0,-1":[0,0,8,0,1,17,17],"1,-1,-1,-1,3,-1":[0,0,8,0,1,17,17],"1,-1,-1,-1,2,-1":[0,0,8,0,1,17,17],"1,-1,-1,-1,4,-1":[1,7,8,0,1,17,9],"1,-1,-1,-1,5,-1":[1,7,8,0,1,17,9],"1,-1,-1,-1,-1,0":[1,0,8,0,0,17,17],"1,-1,-1,-1,-1,3":[0,1,8,0,0,17,17],"1,-1,-1,-1,-1,2":[1,0,8,0,0,17,17],"1,-1,-1,-1,-1,4":[0,7,8,0,0,17,11],"1,-1,-1,-1,-1,5":[0,7,8,0,0,17,11],"-1,0,-1,-1,1,-1":[0,9,7,10,17,0,0],"-1,0,-1,-1,2,-1":[0,2,7,17,17,0,0],"-1,0,-1,-1,3,-1":[0,2,7,17,17,0,0],"-1,0,-1,-1,4,-1":[0,9,7,17,10,0,0],"-1,0,-1,-1,5,-1":[0,9,7,17,10,0,0],"-1,0,-1,-1,-1,1":[0,2,7,17,17,0,0],"-1,0,-1,-1,-1,2":[0,2,7,17,17,0,0],"-1,0,-1,-1,-1,3":[0,2,7,17,17,0,0],"-1,0,-1,-1,-1,4":[0,9,7,17,10,0,0],"-1,0,-1,-1,-1,5":[0,9,7,17,10,0,0],"-1,1,-1,-1,-1,-1":[0,0,0,17,17,9,0],"2,1,-1,-1,-1,-1":[0,0,0,9,17,17,0],"3,1,-1,-1,-1,-1":[0,0,0,9,17,0,17],"4,1,-1,-1,-1,-1":[7,0,0,17,17,2,0],"5,1,-1,-1,-1,-1":[7,0,0,17,17,2,0],"-1,1,-1,0,-1,-1":[0,10,0,17,0,8,8],"-1,1,-1,2,-1,-1":[0,0,0,17,9,17,0],"-1,1,-1,3,-1,-1":[0,0,0,17,17,0,9],"-1,1,-1,4,-1,-1":[6,0,0,17,17,3,0],"-1,1,-1,5,-1,-1":[6,0,0,17,17,3,0],"-1,1,0,-1,-1,-1":[17,9,0,0,17,0,0],"-1,1,2,-1,-1,-1":[0,0,0,17,17,9,0],"-1,1,3,-1,-1,-1":[0,0,0,17,17,8,1],"-1,1,4,-1,-1,-1":[6,0,0,17,17,3,0],"-1,1,5,-1,-1,-1":[8,0,0,17,17,1,0],"-1,1,-1,-1,0,-1":[0,0,0,0,17,17,9],"-1,1,-1,-1,2,-1":[7,0,0,17,17,2,0],"-1,1,-1,-1,3,-1":[7,0,0,17,17,2,0],"-1,1,-1,-1,4,-1":[0,0,0,17,17,9,0],"-1,1,-1,-1,5,-1":[0,0,0,17,17,9,0],"-1,1,-1,-1,-1,0":[7,0,0,17,7,12,0],"-1,1,-1,-1,-1,2":[7,0,0,17,17,2,0],"-1,1,-1,-1,-1,3":[7,0,0,17,17,2,0],"-1,1,-1,-1,-1,4":[0,0,0,17,17,9,0],"-1,1,-1,-1,-1,5":[0,0,0,17,17,9,0]};
const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
function reduced(a,b){if(!b)return "1/0";const d=gcd(a,b)*(b<0?-1:1);return (a/d)+"/"+(b/d);}
const extended=(p,g)=>{const[a,b]=p.split('/').map(Number);if(g===0)return p;if(g===1)return reduced(-b,a);return reduced(a+(g===2?b:-b),b);};
const step=S=>[...new Set([...S,...S.flatMap(x=>[1,2,3].map(g=>extended(x,g)))])];
const source=step(step(["1/0","0/1"])),target=step(source),outer=step(target),ops=[[0,0],[1,0],[0,1],[0,2],[0,3],[2,0],[3,0]],inv=x=>x===2?3:x===3?2:x;
const index=new Map(source.map((x,i)=>[x,i]));let observed=new Set(),rows=new Set(),maxDemand=0,lowCount=0,minSupply=Infinity;
function visit(pairs){let demand=0,terms=[];
for(const [i,[l,r]] of ops.entries()){let z=Array(source.length).fill(-1),eligible=false;
for(const [a,b] of pairs){const x=index.get(extended(a,r)),y=index.get(extended(b,inv(l)));if(x!==undefined&&y!==undefined){z[x]=y;if(x<2&&y<2)eligible=true;}}
if(eligible){const k=z.join(',');if(!(k in WEIGHTS))throw Error('unlisted source type '+k);observed.add(k);demand+=WEIGHTS[k][i];terms.push(k+'@'+i);}}
if(terms.length)rows.add(terms.sort().join(';'));maxDemand=Math.max(maxDemand,demand);if(demand>17)throw Error('overloaded target '+pairs);
}
for(let i=0;i<target.length;i++)for(let j=0;j<target.length;j++){visit([[target[i],target[j]]]);for(let h=i+1;h<target.length;h++)for(let k=0;k<target.length;k++)if(j!==k)visit([[target[i],target[j]],[target[h],target[k]]]);}
for(let [k,row]of Object.entries(WEIGHTS)){if(!observed.has(k)||row.length!==7||row.some(x=>!Number.isInteger(x)||x<0))throw Error('bad weights');let v=row.reduce((a,b)=>a+b,0);minSupply=Math.min(minSupply,v);if(v<43)throw Error('underfunded source '+k);}
const pairs=outer.map(x=>x.split('/').map(Number));
const det=(a,b)=>a[0]*b[1]-a[1]*b[0];
function frame(x,y,z){const l=det(z,y),r=det(x,z);return [l*x[0],r*y[0],l*x[1],r*y[1]];}
function transform(X,Y){const [a,b,c,d]=frame(...X),[e,f,g,h]=frame(...Y);
let M=[e*d-f*c,-e*b+f*a,g*d-h*c,-g*b+h*a],G=M.reduce((d,x)=>gcd(d,x),0)*(M.find(x=>x)<0?-1:1);
return M.map(x=>x/G);}
const exceptional=new Map();for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let i=0;i<pairs.length;i++)if(i!==a)for(let j=i+1;j<pairs.length;j++)if(j!==a)for(let k=0;k<pairs.length;k++)if(k!==b)for(let l=0;l<pairs.length;l++)if(l!==b&&l!==k){let v=transform([pairs[a],pairs[i],pairs[j]],[pairs[b],pairs[k],pairs[l]]);
if(v.every(x=>x!==0)||v[0]*v[3]===v[1]*v[2])throw Error('bad interpolation');exceptional.set(v.join(','),v);}
let maxEntry=0,maxDet=0;for(const v of exceptional.values()){maxEntry=Math.max(maxEntry,...v.map(Math.abs));maxDet=Math.max(maxDet,Math.abs(v[0]*v[3]-v[1]*v[2]));}
const distinctBounds=[];for(let i=0;i<pairs.length;i++)for(let j=i+1;j<pairs.length;j++)distinctBounds.push(Math.abs(det(pairs[i],pairs[j])));
function normalizeM(m){const k=m.reduce((d,x)=>gcd(d,x),0)*(m.find(x=>x)<0?-1:1);return m.map(x=>x/k);}
function markMove(M,j){const[a,b,c,d]=M;return normalizeM([[a,b,c,d],[-c,-d,a,b],[b,-a,d,-c],[a,a+b,c,c+d],[a,b-a,c,d-c],[a+c,b+d,c,d],[a-c,b-d,c,d]][j]);}
const reverseOp=[0,1,2,4,3,6,5],sourcePairs=source.map(x=>x.split('/').map(Number)),sourceIndex=new Map(source.map((v,i)=>[v,i]));
function rationalType(M){const[a,b,c,d]=M;return sourcePairs.map(([u,v])=>sourceIndex.get(reduced(a*u+b*v,c*u+d*v))??-1).join(',');}
const ti=new Map(target.map((v,i)=>[v,i])),tp=target.map(s=>s.split('/').map(Number)),pairSlots=new Map();
function tests(keys){const kc=keys.join(',');if(pairSlots.has(kc))return pairSlots.get(kc);const hit=keys.map(k=>[target[Math.floor(k/target.length)],target[k%target.length]]),slots=new Int16Array(7).fill(-1);for(const[j,[l,r]]of ops.entries()){let z=Array(source.length).fill(-1),ok=false;for(const[a,b]of hit){let x=index.get(extended(a,r)),y=index.get(extended(b,inv(l)));if(x!==undefined&&y!==undefined){z[x]=y;if(x<2&&y<2)ok=true;}}
if(ok){let w=WEIGHTS[z.join(',')];if(!w)throw Error('missing ordinary subtype');slots[j]=w[j];}}pairSlots.set(kc,slots);return slots;}
function worstOutside(M){let pm=0;
for(let j=0;j<7;j++)if(exceptional.has(markMove(M,reverseOp[j]).join(',')))pm|=1<<j;
if(!pm)return 0;let full=[];const[a,b,c,d]=M;for(let i=0;i<tp.length;i++){const[u,v]=tp[i],z=ti.get(reduced(a*u+b*v,c*u+d*v));if(z!==undefined)full.push(i*tp.length+z);}
let max=0;function use(keys){const w=tests(keys);let sum=0,active=false;for(let j=0;j<7;j++)if(w[j]>=0){if(pm&(1<<j))active=true;else sum+=w[j];}if(active&&sum>max)max=sum;}
for(let i=0;i<full.length;i++){use([full[i]]);for(let j=i+1;j<full.length;j++)use([full[i],full[j]]);}if(max>17)throw Error('generic bound');return max;}

function deltaPatch(order,h,num=21,den=10){
 const ls=[];let rest=order;for(let p=2;p<=rest;p++)if(rest%p===0){let m=1;while(rest%p===0){rest/=p;m*=p;}const iv=new Int16Array(m);for(let i=1;i<m;i++)for(let j=1;j<m;j++)if(i*j%m===1){iv[i]=j;break;}ls.push({p,m,iv});}
 const raw=(M,j)=>{const[a,b,c,d]=M;return [[a,b,c,d],[-c,-d,a,b],[b,-a,d,-c],[a,a+b,c,c+d],[a,b-a,c,d-c],[a+c,b+d,c,d],[a-c,b-d,c,d]][j]};
 function canon(M,C,L){const m=L.m,iv=L.iv,md=v=>((v%m)+m)%m,pivot=M.findIndex(x=>iv[md(x)]),s=md(C[pivot])*iv[md(M[pivot])]%m,W=C.map((x,j)=>md(x-s*M[j]));const k=W.findIndex(x=>iv[x]);if(k<0)throw Error('nonprimitive delta');const t=iv[W[k]],A=W.map(x=>x*t%m);let code=0;for(let j=0;j<4;j++)if(j!==pivot&&j!==k)code=code*m+A[j];return {A,code:4*code+k};}
 const P=[...exceptional.values()].filter(M=>M[0]*M[3]-M[1]*M[2]===h),Y=[],yi=new Map(),marks=P.map(M=>Array.from({length:7},(_,j)=>{const m=markMove(M,j),k=m.join(',');if(!yi.has(k)){yi.set(k,Y.length);Y.push(m);}return yi.get(k);}));
 const yiInfo=Y.map(M=>{let pm=0;for(let j=0;j<7;j++)if(exceptional.has(markMove(M,reverseOp[j]).join(',')))pm|=1<<j;
   const[a,b,c,d]=M,hit=[];for(let k=0;k<tp.length;k++){const[u,v]=tp[k],z=ti.get(reduced(a*u+b*v,c*u+d*v));if(z!==undefined)hit.push([k,z]);}return {pm,hit}; });
 const cache=new Map();
 function capAt(y,vec){const{pm,hit}=yiInfo[y],full=[];for(const[i,k]of hit){const[u,v]=tp[i],[a,b]=tp[k];if(vec.every((C,l)=>((C[0]*u+C[1]*v)*b-(C[2]*u+C[3]*v)*a)%ls[l].m===0))full.push(i*tp.length+k);}
 const tag=pm+'|'+full.join(',');if(cache.has(tag))return cache.get(tag);let outside=0,active=false;if(full.length>=1&&full.length<=2){const w=tests(full);for(let j=0;j<7;j++)if(w[j]>=0){if(pm&(1<<j))active=true;else outside+=w[j];}}
 const room=43*den-num*(active?outside:0);cache.set(tag,room);return room;}
 const psi=ls.reduce((s,l)=>s*(l.m+l.m/l.p),1),X=P.reduce((s,M)=>{const z=M.filter(x=>x===0).length;if(z<1||z>2)throw Error('rational zero count');return s+z*psi-(z===2?1:0);},0),arcs=new Int32Array(7*X),targetIDs=new Map(),cost=[],radix=ls.reduce((s,l)=>s*(4*l.m*l.m),1);let seenX=0;
 for(let i=0;i<P.length;i++){
 const M=P[i],seen=new Set();for(let z=0;z<4;z++)if(M[z]===0){const lists=ls.map(({m,p,iv})=>{const pivot=M.findIndex(x=>iv[(x%m+m)%m]),[j,k]=[0,1,2,3].filter(v=>v!==pivot&&v!==z),out=[];for(let t=0;t<m;t++){let A=[0,0,0,0];A[j]=1;A[k]=t;out.push(A);}for(let t=0;t<m;t+=p){let A=[0,0,0,0];A[j]=t;A[k]=1;out.push(A);}return out;});
 function enumerate(l,C){if(l<ls.length){for(const A of lists[l])enumerate(l+1,[...C,A]);return;}
 let code=0;for(let j=0;j<C.length;j++)code=code*4*ls[j].m**2+canon(M,C[j],ls[j]).code;if(seen.has(code))return;seen.add(code);
 for(let j=0;j<7;j++){const y=marks[i][j],V=[],N=Y[y];let ck=0;for(let l=0;l<ls.length;l++){const q=canon(N,raw(C[l],j),ls[l]);V.push(q.A);ck=ck*(4*ls[l].m**2)+q.code;}const id=y*radix+ck;if(!targetIDs.has(id)){targetIDs.set(id,targetIDs.size);cost.push(capAt(y,V));}arcs[7*seenX+j]=targetIDs.get(id);}seenX++;}
 enumerate(0,[]);}}
 if(seenX!==X)throw Error('projective tangent enumeration '+X+' '+seenX);
 const Z=cost.length,N=X+Z+2,S=N-2,T=N-1,E=2*(8*X+Z+1),head=new Int32Array(N).fill(-1),to=new Int32Array(E),next=new Int32Array(E),cap=new Uint16Array(E);let ptr=0;
 function edge(i,j,c){to[ptr]=j;cap[ptr]=c;next[ptr]=head[i];head[i]=ptr++;to[ptr]=i;next[ptr]=head[j];head[j]=ptr++;}
 const need=43*num;for(let i=0;i<X;i++){edge(S,i,need);for(let j=0;j<7;j++)edge(i,X+arcs[7*i+j],need);}for(let j=0;j<Z;j++)edge(X+j,T,cost[j]);
 const lev=new Int32Array(N),cur=new Int32Array(N),queue=new Int32Array(N);let val=0,rounds=0;
 for(;;){lev.fill(-1);lev[S]=0;let l=0,r=1;queue[0]=S;while(l<r){let u=queue[l++];for(let e=head[u];e>=0;e=next[e])if(cap[e]&&lev[to[e]]<0){lev[to[e]]=lev[u]+1;queue[r++]=to[e];}}if(lev[T]<0)break;
 cur.set(head);function send(u,v){if(u===T)return v;for(let e=cur[u];e>=0;e=next[e]){cur[u]=e;if(cap[e]&&lev[to[e]]===lev[u]+1){let k=send(to[e],Math.min(v,cap[e]));if(k){cap[e]-=k;cap[e^1]+=k;return k;}}cur[u]=next[e];}return 0;}let k;while((k=send(S,need)))val+=k;rounds++;}
 let missing=0;for(let i=0;i<X;i++){let n=0;for(let e=head[i];e>=0;e=next[e])if(!(e&1))n+=cap[e^1];if(n!==need)missing++;}for(let j=0;j<Z;j++){let n=0;for(let e=head[X+j];e>=0;e=next[e])if(e&1)n+=cap[e];if(n>cost[j])throw Error('target overload');}
 return {order,h,num,den,source:X,targets:Z,demand:need*X,flow:val,missing,rounds};
}
function rationalCheck(){const num=43,den=17;
function patch(P,need,omitted){
 const XT=[...P.values()].sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]||x[3]-y[3]),xs=new Map(XT.map((x,i)=>[x.join(','),i])),YT=[],ys=new Map(),ar=[];
 function putY(y){let k=y.join(',');if(!ys.has(k)){ys.set(k,YT.length);YT.push(y);}return ys.get(k)}
 let xc=0;for(const x of XT){const a=[...new Set(Array.from({length:7},(_,j)=>putY(markMove(x,j))))];ar.push(a);xc+=a.length;}
 let maxMagnitude=0;const capY=[],external=new Map();
 for(const y of YT){const n=43*den-num*worstOutside(y);if(n<0)throw Error('negative worst cap');capY.push(n);}
 const X=XT.length,Y=YT.length,N=X+Y+2,S=N-2,T=N-1,A=2*(X+Y+xc)+10,head=new Int32Array(N).fill(-1),to=new Int32Array(A),next=new Int32Array(A),cap=new Int32Array(A),orig=new Int32Array(A);let ptr=0;
 function edge(i,j,c){to[ptr]=j;cap[ptr]=orig[ptr]=c;next[ptr]=head[i];head[i]=ptr++;to[ptr]=i;next[ptr]=head[j];head[j]=ptr++;}
 for(let i=0;i<X;i++){edge(S,i,need);for(const j of ar[i])edge(i,X+j,need);}
 for(let j=0;j<Y;j++)edge(X+j,T,capY[j]);
 const levels=new Int32Array(N),current=new Int32Array(N),queue=new Int32Array(N);let obj=0,rounds=0;
 for(;;){levels.fill(-1);levels[S]=0;let l=0,h=1;queue[0]=S;while(l<h){let u=queue[l++];for(let e=head[u];e>=0;e=next[e])if(cap[e]>0&&levels[to[e]]<0){levels[to[e]]=levels[u]+1;queue[h++]=to[e];}}if(levels[T]<0)break;
   current.set(head);function send(u,flow){if(u===T)return flow;for(let e=current[u];e>=0;e=next[e]){current[u]=e;if(cap[e]&&levels[to[e]]===levels[u]+1){let ret=send(to[e],Math.min(flow,cap[e]));if(ret){cap[e]-=ret;cap[e^1]+=ret;return ret;}}current[u]=next[e];}return 0;}
   let v;while((v=send(S,2147483647)))obj+=v;rounds++;}
 const deficit=need*X-obj;let certificateBad=0;for(let i=0;i<X;i++){let o=0;for(let e=head[i];e>=0;e=next[e])if((e&1)===0&&to[e]!==T)o+=orig[e]-cap[e];if(o!==need)certificateBad++;}
 let boundary=0;for(let j=0;j<Y;j++){let r=0;for(let e=head[X+j];e>=0;e=next[e])if((e&1)===1)r+=cap[e];if(r>capY[j])throw Error('invalid target');if(levels[X+j]>=0)boundary++;}
 const res={X,Y,external:external.size,objective:obj,required:need*X,deficit,rounds,unsupplied:certificateBad,affectedTarget:boundary,maxMagnitude,primeCut:2*maxMagnitude*maxMagnitude};

 return res;
}

const groups=new Map();for(const[k,M]of exceptional){let d=Math.abs(M[0]*M[3]-M[1]*M[2]);if(!groups.has(d))groups.set(d,new Map());groups.get(d).set(k,M);}const out=[];for(const[d,G]of [...groups].sort((a,b)=>a[0]-b[0])){const r=patch(G,43*num,new Set());out.push({det:d,sources:r.X,targets:r.Y,required:r.required,flow:r.objective,missing:r.unsupplied});}return out;
}
function repairOdd(){
function decorated(m,mode='full',bit=0) {
 const mod=x=>(x%m+m)%m;
 const group=[],ix=new Map();let key;
if(mode==='tangent'){
 const iMod=new Int32Array(m);iMod[1]=1;for(let i=2;i<m;i++)iMod[i]=m-Math.floor(m/i)*iMod[m%i]%m;
 key=function(A){const q=A.map(mod),f=q.find(x=>x!==0);if(!f)throw Error('projectivizing zero');const t=iMod[f];return q.reduce((s,x)=>s*m+x*t%m,0);}
 for(let a=0;a<m;a++)for(let b=0;b<m;b++)for(let c=0;c<m;c++)for(let d=0;d<m;d++){const A=[a,b,c,d];if(A.find(x=>x!==0)!==1)continue;ix.set(key(A),group.length);group.push(A);}

}else if(mode==='last3'||mode==='last2'){
 key=x=>x.reduce((s,y)=>s*m+mod(y),0);
 for(let a=0;a<m;a++)for(let b=0;b<m;b++)for(let c=0;c<m;c++)for(let d=0;d<m;d++){const A=[a,b,c,d];if(A.every(x=>x===0))continue;ix.set(key(A),group.length);group.push(A);}
}else if(mode==='nine'){
 const iv=new Int16Array(m);for(let a=1;a<m;a++)for(let b=1;b<m;b++)if(a*b%m===1){iv[a]=b;break;}
 key=A=>{const x=A.map(mod),u=x.find(a=>iv[a]);if(u===undefined)throw Error('nonprimitive tangent');return x.reduce((s,y)=>s*m+y*iv[u]%m,0);};
 for(let a=0;a<m;a++)for(let b=0;b<m;b++)for(let c=0;c<m;c++)for(let d=0;d<m;d++){const x=[a,b,c,d];if(x.find(z=>iv[z])!==1)continue;ix.set(key(x),group.length);group.push(x);}
}else{
 key=x=>x.reduce((s,y)=>s*m+mod(y),0);
 const gcd3=(a,b)=>b?gcd3(b,a%b):a;
 function bez(a,b){if(!b)return [a,1,0];const[d,u,v]=bez(b,a%b);return [d,v,u-Math.floor(a/b)*v];}
 for(let a=0;a<m;a++)for(let c=0;c<m;c++){
   if(gcd3(gcd3(a,c),m)!==1)continue;
   const[g,x,y]=bez(a,c),[,s]=bez(g,m);
   for(let k=0;k<m;k++){const M=[a,mod(k*a-s*y),c,mod(k*c+s*x)];if(mod(M[0]*M[3]-M[1]*M[2])!==1||ix.has(key(M)))throw Error('local group enumeration');ix.set(key(M),group.length);group.push(M);}
 }

}
 function raw(M,j){const[a,b,c,d]=M;switch(j){case 0:return M;case 1:return[-c,-d,a,b];case 2:return[b,-a,d,-c];case 3:return[a,a+b,c,c+d];case 4:return[a,b-a,c,d-c];case 5:return[a+c,b+d,c,d];default:return[a-c,b-d,c,d];}}
 const move=new Uint32Array(group.length*14);
 for(let i=0;i<group.length;i++)for(let j=0;j<7;j++){const M=raw(group[i],j),k=14*i+2*j;move[k]=ix.get(key(M));move[k+1]=ix.get(key(M.map(x=>-x)));}
 function net(h){
 const P=[...exceptional.values()].filter(M=>M[0]*M[3]-M[1]*M[2]===h),pi=new Set(P.map(x=>x.join(','))),Y=[],yi=new Map();
 const contact=P.map(M=>Array.from({length:7},(_,j)=>{const R=raw(M,j),s=R.find(x=>x)<0?1:0,A=markMove(M,j),k=A.join(',');if(!yi.has(k)){yi.set(k,Y.length);Y.push(A);}return [yi.get(k),s];}));
 const meta=Y.map(M=>{let pm=0;for(let j=0;j<7;j++)if(exceptional.has(markMove(M,reverseOp[j]).join(',')))pm|=1<<j; const[a,b,c,d]=M,hit=[];for(let i=0;i<tp.length;i++){const[u,v]=tp[i],z=ti.get(reduced(a*u+b*v,c*u+d*v));if(z!==undefined)hit.push([i,z]);}return {pm,hit};});
 const za=group.map(M=>M.reduce((z,x,j)=>z+(!x?(1<<j):0),0));
 function room(y,g){const{pm,hit}=meta[y],A=group[g],full=[];for(const[i,k]of hit){const[u,v]=tp[i],[a,b]=tp[k];if(mod((A[0]*u+A[1]*v)*b-(A[2]*u+A[3]*v)*a)===0)full.push(i*tp.length+k);}
 if(full.length<1||full.length>2)return 17;const w=tests(full);let outside=0;for(let j=0;j<7;j++)if(!(pm&(1<<j))&&w[j]>=0)outside+=w[j];if(outside>17)throw Error('outside cap');return 17-outside;}
 const roots=[];for(let u=0;u<m;u++)if(mode==='full'&&mod(u*u*h)===1)roots.push(u);
 const seq=[],arcs=[],cost=[],tid=new Map();let coherent=0;
 for(let i=0;i<P.length;i++){const M=P[i],sm=M.reduce((z,x,j)=>z+(!x?(1<<j):0),0),same=new Set(roots.map(u=>ix.get(key(M.map(x=>u*x)))));
   for(let g=0;g<group.length;g++){if(!(za[g]&sm))continue;if(mode!=='full'){const[a,b,c,d]=M,[aa,bb,cc,dd]=group[g];if(mode==='last2'){if(key(M)===key(group[g]))continue;if(mod(d*aa-c*bb-b*cc+a*dd)!==bit)continue;}else if((d*aa-c*bb-b*cc+a*dd)%(mode==='nine'?3:m)!==0)continue;}if(same.has(g)){coherent++;continue;}
     const row=[];for(let j=0;j<7;j++){const[y,s]=contact[i][j],f=move[14*g+2*j+s],k=y*group.length+f;if(!tid.has(k)){tid.set(k,tid.size);cost.push(room(y,f));}const v=tid.get(k);if(!row.includes(v))row.push(v);}arcs.push(row);seq.push([i,g]);
   }
 }
 const X=arcs.length,Z=cost.length,N=X+Z+2,S=N-2,T=N-1,E=2*(8*X+Z+1),head=new Int32Array(N).fill(-1),to=new Int32Array(E),next=new Int32Array(E),cap=new Uint8Array(E);let ptr=0;
 function edge(i,j,c){to[ptr]=j;cap[ptr]=c;next[ptr]=head[i];head[i]=ptr++;to[ptr]=i;next[ptr]=head[j];head[j]=ptr++;}
 for(let i=0;i<X;i++){edge(S,i,43);for(const j of arcs[i])edge(i,X+j,43);}for(let j=0;j<Z;j++)edge(X+j,T,cost[j]);
 const lev=new Int32Array(N),cur=new Int32Array(N),queue=new Int32Array(N);let val=0,rounds=0;
 for(;;){lev.fill(-1);lev[S]=0;let l=0,r=1;queue[0]=S;
 while(l<r){const u=queue[l++];for(let e=head[u];e>=0;e=next[e])if(cap[e]&&lev[to[e]]<0){lev[to[e]]=lev[u]+1;queue[r++]=to[e];}}if(lev[T]<0)break;cur.set(head);
 function send(u,v){if(u===T)return v;for(let e=cur[u];e>=0;e=next[e]){cur[u]=e;if(cap[e]&&lev[to[e]]===lev[u]+1){const k=send(to[e],Math.min(v,cap[e]));if(k){cap[e]-=k;cap[e^1]+=k;return k;}}cur[u]=next[e];}return 0;}
 let k;while((k=send(S,43)))val+=k;rounds++;}
 let unfunded=0;for(let i=0;i<X;i++){let v=0;for(let e=head[i];e>=0;e=next[e])if(!(e&1))v+=cap[e^1];if(v!==43)unfunded++;}
 for(let j=0;j<Z;j++){let v=0;for(let e=head[X+j];e>=0;e=next[e])if(e&1)v+=cap[e];if(v>cost[j])throw Error('incoherent target overload');}
 const record={m,h,localGroup:group.length,coherent,sources:X,targets:Z,demand:43*X,flow:val,unfunded,rounds};if(!unfunded||mode==='tangent'||mode==='nine')return record;const ysForStar=Y;

function predecessorSearch(){
const ar=arcs,residual=cost,goal=43,Y=cost.length,limit=10000,OT=[],oi=new Int32Array(X).fill(-1),stars=[],keep=new Set(),sourceIndex=new Map(seq.map(([i,g],x)=>[i*group.length+g,x])),mi=new Map(P.map((M,i)=>[M.join(','),i]));
function normpair(M,A){const neg=M.find(x=>x)<0;return [mi.get(normalizeM(M).join(',')),ix.get(key(neg?A.map(v=>-v):A))];}
function inv([a,b,c,d]){return [d,-b,-c,a];}function D([a,b,c,d]){return [a,-b,-c,d];}
for(let x=0;x<X;x++)if(oi[x]<0){const[i,g]=seq[x],M=P[i],A=group[g],states=[[M,A],[inv(M),inv(A)],[D(M),D(A)],[D(inv(M)),D(inv(A))]];
 const ids=[...new Set(states.map(([z,B])=>{let[u,b]=normpair(z,B);return sourceIndex.get(u*group.length+b);} ))];
 if(ids.includes(undefined))throw Error('decorated symmetries');for(let j of ids)oi[j]=OT.length;OT.push(ids);
}
for(let x=0;x<X;x++){const[i,g]=seq[x],M=P[i];for(const ops of (m%2===0?[[0,1],[0,2],[0,3],[0,4],[0,5],[0,6]]:[[0,2,3,4],[0,1,5,6]])){const ids=[];let good=true;
 for(const o of ops){const[y,s]=contact[i][o],W=ysForStar[y],j=move[14*g+2*o+s],A=group[j],u=mi.get(W.join(',')),idx=u===undefined?undefined:sourceIndex.get(u*group.length+j);
  if(idx===undefined||(m%2!==0&&W[2]===0&&W[0]===W[3]&&A[2]===0&&A[0]===A[3])){good=false;break;}ids.push(oi[idx]);}
 if(good){const z=[...new Set(ids)].sort((a,b)=>a-b),k=z.join(',');if(!keep.has(k)){keep.add(k);stars.push(z);}}
}}
function flow(gone){
const N=X+Y+2,S=N-2,T=N-1,A=2*(X+Y+7*X)+10,H=new Int32Array(N).fill(-1),to=new Int32Array(A),nx=new Int32Array(A),cap=new Uint8Array(A);let ptr=0;
function edge(i,j,c){to[ptr]=j;cap[ptr]=c;nx[ptr]=H[i];H[i]=ptr++;to[ptr]=i;nx[ptr]=H[j];H[j]=ptr++;}
let req=0;for(let i=0;i<X;i++)if(!(gone>>BigInt(oi[i])&1n)){edge(S,i,goal);req+=goal;for(const j of ar[i])edge(i,X+j,255);}
for(let j=0;j<Y;j++)edge(X+j,T,residual[j]);
let val=0;const lev=new Int32Array(N),cur=new Int32Array(N),queue=new Int32Array(N);
while(true){lev.fill(-1);lev[S]=0;let l=0,h=1;queue[0]=S;while(l<h){let u=queue[l++];for(let e=H[u];e>=0;e=nx[e])if(cap[e]&&lev[to[e]]<0){lev[to[e]]=lev[u]+1;queue[h++]=to[e];}}if(lev[T]<0)break;
cur.set(H);function send(u,v){if(u===T)return v;for(let e=cur[u];e>=0;e=nx[e]){cur[u]=e;if(cap[e]&&lev[to[e]]===lev[u]+1){let k=send(to[e],Math.min(v,cap[e]));if(k){cap[e]-=k;cap[e^1]+=k;return k;}}cur[u]=nx[e];}return 0;}let inc;while((inc=send(S,goal)))val+=inc;}
if(val===req){
 for(let i=0;i<X;i++)if(!(gone>>BigInt(oi[i])&1n)){let total=0;for(let e=H[i];e>=0;e=nx[e])if((e&1)===0)total+=cap[e^1];if(total!==goal)throw Error('selected source underfunded');}
 for(let j=0;j<Y;j++){let total=0;for(let e=H[X+j];e>=0;e=nx[e])if((e&1)===1)total+=cap[e];if(total>residual[j])throw Error('selected target overloaded');}
 return null;
 }const set=new Set();for(let i=0;i<X;i++)if(lev[i]>=0)set.add(oi[i]);return {set,def:req-val};}
let nodes=0,passes=0,deep=0,counter=null;const visited=new Set();function prove(gone,depth){if(visited.has(gone))return true;visited.add(gone);nodes++;deep=Math.max(deep,depth);if(nodes>limit){counter={limit};return false;}let q=flow(gone);if(q===null){passes++;return true;}let cand=stars.filter(s=>s.every(j=>q.set.has(j)));if(!cand.length){const amt=[...q.set].flatMap(j=>OT[j]);counter={def:q.def,words:amt.length,set:amt.length<=60?amt.map(i=>seq[i]):[],depth};return false;}cand.sort((a,b)=>a.length-b.length);const selected=cand[0];for(let j of selected)if(!prove(gone|(1n<<BigInt(j)),depth+1))return false;return true;}

const ok=prove(0n,0);return {ok,orbits:OT.length,stars:stars.length,nodes,passes,deep,counter};
}
record.restricted=predecessorSearch();return record;

 }
 return net;
}
const probe=decorated(3,'full'),last=decorated(3,'last3');return [probe(1),probe(-1),last(1)];}
function parityCheck(WEIGHTS,hard){
const L=16;for(const k of Object.keys(WEIGHTS)){const old=WEIGHTS[k],s=43-old[0],v=[17*L,...old.slice(1).map(w=>Math.floor(26*L*w/s))],left=43*L-v.reduce((a,b)=>a+b,0),order=[1,2,3,4,5,6].sort((i,j)=>(26*L*old[j])%s-(26*L*old[i])%s||i-j);for(let j=0;j<left;j++)v[order[j]]++;if(v.slice(1).some((x,i)=>x>old[i+1]*L))throw Error('projective budget');WEIGHTS[k]=v;}const ti=new Map(target.map((v,i)=>[v,i])),tp=target.map(s=>s.split('/').map(Number)),pairSlots=new Map();
function tests(keys){const kc=keys.join(',');if(pairSlots.has(kc))return pairSlots.get(kc);const hit=keys.map(k=>[target[Math.floor(k/target.length)],target[k%target.length]]),slots=new Int16Array(7).fill(-1);for(const[j,[l,r]]of ops.entries()){let z=Array(source.length).fill(-1),ok=false;for(const[a,b]of hit){let x=index.get(extended(a,r)),y=index.get(extended(b,inv(l)));if(x!==undefined&&y!==undefined){z[x]=y;if(x<2&&y<2)ok=true;}}
if(ok){let w=WEIGHTS[z.join(',')];if(!w)throw Error('missing ordinary subtype');slots[j]=w[j];}}pairSlots.set(kc,slots);return slots;}
function decorated(m,mode='full',color=0) {
 const mod=x=>(x%m+m)%m;
 const group=[],ix=new Map();let key;
if(mode==='tangent'){
 const iMod=new Int32Array(m);iMod[1]=1;for(let i=2;i<m;i++)iMod[i]=m-Math.floor(m/i)*iMod[m%i]%m;
 key=function(A){const q=A.map(mod),f=q.find(x=>x!==0);if(!f)throw Error('projectivizing zero');const t=iMod[f];return q.reduce((s,x)=>s*m+x*t%m,0);}
 for(let a=0;a<m;a++)for(let b=0;b<m;b++)for(let c=0;c<m;c++)for(let d=0;d<m;d++){const A=[a,b,c,d];if(A.find(x=>x!==0)!==1)continue;ix.set(key(A),group.length);group.push(A);}

}else if(mode==='last3'){
 key=x=>x.reduce((s,y)=>s*m+mod(y),0);
 for(let a=0;a<m;a++)for(let b=0;b<m;b++)for(let c=0;c<m;c++)for(let d=0;d<m;d++){const A=[a,b,c,d];if(A.every(x=>x===0))continue;ix.set(key(A),group.length);group.push(A);}
}else if(mode==='nine'){
 const iv=new Int16Array(m);for(let a=1;a<m;a++)for(let b=1;b<m;b++)if(a*b%m===1){iv[a]=b;break;}
 key=A=>{const x=A.map(mod),u=x.find(a=>iv[a]);if(u===undefined)throw Error('nonprimitive tangent');return x.reduce((s,y)=>s*m+y*iv[u]%m,0);};
 for(let a=0;a<m;a++)for(let b=0;b<m;b++)for(let c=0;c<m;c++)for(let d=0;d<m;d++){const x=[a,b,c,d];if(x.find(z=>iv[z])!==1)continue;ix.set(key(x),group.length);group.push(x);}
}else{
 key=x=>x.reduce((s,y)=>s*m+mod(y),0);
 const gcd3=(a,b)=>b?gcd3(b,a%b):a;
 function bez(a,b){if(!b)return [a,1,0];const[d,u,v]=bez(b,a%b);return [d,v,u-Math.floor(a/b)*v];}
 for(let a=0;a<m;a++)for(let c=0;c<m;c++){
   if(gcd3(gcd3(a,c),m)!==1)continue;
   const[g,x,y]=bez(a,c),[,s]=bez(g,m);
   for(let k=0;k<m;k++){const M=[a,mod(k*a-s*y),c,mod(k*c+s*x)];if(mod(M[0]*M[3]-M[1]*M[2])!==1||ix.has(key(M)))throw Error('local group enumeration');ix.set(key(M),group.length);group.push(M);}
 }

}
 function raw(M,j){const[a,b,c,d]=M;switch(j){case 0:return M;case 1:return[-c,-d,a,b];case 2:return[b,-a,d,-c];case 3:return[a,a+b,c,c+d];case 4:return[a,b-a,c,d-c];case 5:return[a+c,b+d,c,d];default:return[a-c,b-d,c,d];}}
 const move=new Uint32Array(group.length*14);
 for(let i=0;i<group.length;i++)for(let j=0;j<7;j++){const M=raw(group[i],j),k=14*i+2*j;move[k]=ix.get(key(M));move[k+1]=ix.get(key(M.map(x=>-x)));}
 function net(h){
 const P=[...exceptional.values()].filter(M=>M[0]*M[3]-M[1]*M[2]===h),pi=new Set(P.map(x=>x.join(','))),Y=[],yi=new Map();
 const contact=P.map(M=>Array.from({length:7},(_,j)=>{const R=raw(M,j),s=R.find(x=>x)<0?1:0,A=markMove(M,j),k=A.join(',');if(!yi.has(k)){yi.set(k,Y.length);Y.push(A);}return [yi.get(k),s];}));
 const meta=Y.map(M=>{let pm=0;for(let j=0;j<7;j++)if(exceptional.has(markMove(M,reverseOp[j]).join(',')))pm|=1<<j; const[a,b,c,d]=M,hit=[];for(let i=0;i<tp.length;i++){const[u,v]=tp[i],z=ti.get(reduced(a*u+b*v,c*u+d*v));if(z!==undefined)hit.push([i,z]);}return {pm,hit};});
 const za=group.map(M=>M.reduce((z,x,j)=>z+(!x?(1<<j):0),0));
 function parity(A){const vs=[[1,0],[0,1],[1,1]],key=([u,v])=>2*u+v,ix=new Map(vs.map((x,i)=>[key(x),i])),q=vs.map(([u,v])=>ix.get(key([(A[0]*u+A[1]*v)%2,(A[2]*u+A[3]*v)%2])));let odd=0;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(q[i]>q[j])odd^=1;return odd;}
 const colors=group.map(parity),reservations=new Map();function room(y,g){const{pm,hit}=meta[y],A=group[g],full=[];for(const[i,k]of hit){const[u,v]=tp[i],[a,b]=tp[k];if(mod((A[0]*u+A[1]*v)*b-(A[2]*u+A[3]*v)*a)===0)full.push(i*tp.length+k);}
 const c=colors[g],tag=pm+'|'+c+'|'+full.join(',');if(reservations.has(tag))return reservations.get(tag);let max=0;function use(K){const ws=tests(K);let ext=0,active=false;for(let j=0;j<7;j++)if(ws[j]>=0&&((c^(j?1:0))===color)){if(pm&(1<<j))active=true;else ext+=ws[j];}if(active)max=Math.max(max,ext);}
 for(let i=0;i<full.length;i++){use([full[i]]);for(let j=i+1;j<full.length;j++)use([full[i],full[j]]);}const n=17*L-max;if(n<0)throw Error('parity reserve');reservations.set(tag,n);return n;}
 const roots=[];
 const seq=[],arcs=[],cost=[],tid=new Map();let coherent=0;
 for(let i=0;i<P.length;i++){const M=P[i],sm=M.reduce((z,x,j)=>z+(!x?(1<<j):0),0),same=new Set(roots.map(u=>ix.get(key(M.map(x=>u*x)))));
   for(let g=0;g<group.length;g++){if(colors[g]!==color||!(za[g]&sm))continue;if(mode!=='full'){const[a,b,c,d]=M,[aa,bb,cc,dd]=group[g];if((d*aa-c*bb-b*cc+a*dd)%(mode==='nine'?3:m)!==0)continue;}if(same.has(g)){coherent++;continue;}
     const row=[];for(let j=0;j<7;j++){const[y,s]=contact[i][j],f=move[14*g+2*j+s],k=y*group.length+f;if(!tid.has(k)){tid.set(k,tid.size);cost.push(room(y,f));}const v=tid.get(k);if(!row.includes(v))row.push(v);}arcs.push(row);seq.push([i,g]);
   }
 }
 const X=arcs.length,Z=cost.length,N=X+Z+2,S=N-2,T=N-1,E=2*(8*X+Z+1),head=new Int32Array(N).fill(-1),to=new Int32Array(E),next=new Int32Array(E),cap=new Uint16Array(E);let ptr=0;
 function edge(i,j,c){to[ptr]=j;cap[ptr]=c;next[ptr]=head[i];head[i]=ptr++;to[ptr]=i;next[ptr]=head[j];head[j]=ptr++;}
 for(let i=0;i<X;i++){edge(S,i,43*L);for(const j of arcs[i])edge(i,X+j,43*L);}for(let j=0;j<Z;j++)edge(X+j,T,cost[j]);
 const lev=new Int32Array(N),cur=new Int32Array(N),queue=new Int32Array(N);let val=0,rounds=0;
 for(;;){lev.fill(-1);lev[S]=0;let l=0,r=1;queue[0]=S;
 while(l<r){const u=queue[l++];for(let e=head[u];e>=0;e=next[e])if(cap[e]&&lev[to[e]]<0){lev[to[e]]=lev[u]+1;queue[r++]=to[e];}}if(lev[T]<0)break;cur.set(head);
 function send(u,v){if(u===T)return v;for(let e=cur[u];e>=0;e=next[e]){cur[u]=e;if(cap[e]&&lev[to[e]]===lev[u]+1){const k=send(to[e],Math.min(v,cap[e]));if(k){cap[e]-=k;cap[e^1]+=k;return k;}}cur[u]=next[e];}return 0;}
 let k;while((k=send(S,43*L)))val+=k;rounds++;}
 let unfunded=0;for(let i=0;i<X;i++){let v=0;for(let e=head[i];e>=0;e=next[e])if(!(e&1))v+=cap[e^1];if(v!==43*L)unfunded++;}
 for(let j=0;j<Z;j++){let v=0;for(let e=head[X+j];e>=0;e=next[e])if(e&1)v+=cap[e];if(v>cost[j])throw Error('incoherent target overload');}
 const record={m,h,localGroup:group.length,coherent,sources:X,targets:Z,demand:43*L*X,flow:val,unfunded,rounds};return record;

}
 return net;
}

const out=[];for(const color of [0,1]){const probe=decorated(2,'full',color);for(const d of hard)for(const h of [d,-d]){const row=probe(h);if(row.unfunded||row.flow!==row.demand)throw Error('even '+color+','+h);out.push({color,...row});}}return out;}

const run=process.argv[2]??'all',expected=JSON.parse(readFileSync(new URL('./zero-mask-full-rate-results.json',import.meta.url),'utf8')),frame=JSON.parse(readFileSync(new URL('./zero-mask-interpolation-results.json',import.meta.url),'utf8'));
const eq=(a,b,why)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(why);};
const hard=expected.rational.filter(x=>x.missing).map(x=>x.det);
if(!['all','rational','even','odd','case'].includes(run))throw Error('usage: all | rational | even | odd | case ORDER SIGNED_DETERMINANT');
if(run==='all'||run==='rational'){const rational=rationalCheck();eq(rational,expected.rational,'worst-case rational allocations');}
if(run==='all'||run==='even'){const even=parityCheck(Object.fromEntries(Object.entries(WEIGHTS).map(([k,w])=>[k,[...w]])),hard);eq(even,expected.even,'even homogeneous ranks');}
if(run==='all'||run==='odd'){const patches=[];for(const d of frame.nontrivialOrders.filter(d=>d%2))for(const a of hard)for(const h of [a,-a]){const r=deltaPatch(d,h,43,17);if(r.missing&&(d!==3||Math.abs(h)!==1))throw Error('unsettled odd case');patches.push(r);}eq(patches,expected.odd,'odd discrepancy networks');const repairs=repairOdd();if(repairs.some(r=>r.unfunded&&!r.restricted?.ok))throw Error('odd order-three rank case');eq(repairs,expected.repairs,'three-adic signed rank repairs');}
if(run==='case'){const d=Number(process.argv[3]),h=Number(process.argv[4]);if(!frame.nontrivialOrders.includes(d)||d%2!==1||!hard.includes(Math.abs(h)))throw Error('unknown odd case');const r=deltaPatch(d,h,43,17);eq(r,expected.odd.find(q=>q.order===d&&q.h===h),'individual network');console.log(JSON.stringify(r,null,2));}
else console.log(JSON.stringify({phase:run,rate:'43/17',rationalStrata:expected.rational.length,evenNetworks:expected.even.length,oddNetworks:expected.odd.length,orderThreeRankCases:expected.repairs.length},null,2));
