import {readFileSync} from 'node:fs';
const num=21,den=10;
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
const frame=JSON.parse(readFileSync(new URL('./zero-mask-interpolation-results.json',import.meta.url),'utf8'));
const rationalRows=[];const groups=new Map();for(const[k,M]of exceptional){let d=Math.abs(M[0]*M[3]-M[1]*M[2]);if(!groups.has(d))groups.set(d,new Map());groups.get(d).set(k,M);}
function grouping(){const out=[];for(const[d,G]of [...groups].sort((a,b)=>a[0]-b[0])){const r=patch(G,43*num,new Set());out.push({det:d,sources:r.X,targets:r.Y,required:r.required,flow:r.objective,missing:r.unsupplied});}return out;}
const cmd=process.argv[2]??'all';
if(cmd==='case'){
 let d=Number(process.argv[3]),h=Number(process.argv[4]);if(!frame.nontrivialOrders.includes(d)||![1,16,20,36,48].includes(Math.abs(h)))throw Error('unknown discrepancy case');
 const r=deltaPatch(d,h,num,den);if(r.missing||r.flow!==r.demand)throw Error('infeasible case '+d+','+h);console.log(JSON.stringify(r,null,2));
}else if(cmd==='all'||cmd==='rational'){
 const rational=grouping(),need=rational.filter(r=>r.missing).map(r=>r.det);
 if(need.join(',')!=='1,16,20,36,48')throw Error('unexpected exceptional stratum list');
 if(cmd==='rational'){console.log(JSON.stringify({groups:rational.length,repair:need},null,2));}
 else{const wanted=JSON.parse(readFileSync(new URL('./zero-mask-general-results.json',import.meta.url),'utf8'));if(JSON.stringify(wanted.rational)!==JSON.stringify(rational))throw Error('rational outputs');
 const finite=[];for(const d of frame.nontrivialOrders)for(const a of need)for(const h of [a,-a]){const r=deltaPatch(d,h,num,den);if(r.missing||r.flow!==r.demand)throw Error('infeasible case '+d+','+h);finite.push(r);}
 if(JSON.stringify(finite)!==JSON.stringify(wanted.finite))throw Error('discrepancy outputs');console.log(JSON.stringify({groups:rational.length,orders:frame.nontrivialOrders.length,patches:finite.length,sourceInstances:finite.reduce((s,r)=>s+r.source,0),tokens:finite.reduce((s,r)=>s+r.flow,0)},null,2));}
}else throw Error('usage: all | rational | case ORDER SIGNED_DETERMINANT');
