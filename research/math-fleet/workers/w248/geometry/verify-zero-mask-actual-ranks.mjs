import {readFileSync} from 'node:fs';
function verify(){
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
function patch(P,need,omitted){
 const XT=[...P.values()].sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]||x[3]-y[3]),xs=new Map(XT.map((x,i)=>[x.join(','),i])),YT=[],ys=new Map(),ar=[];
 function putY(y){let k=y.join(',');if(!ys.has(k)){ys.set(k,YT.length);YT.push(y);}return ys.get(k)}
 let xc=0;for(const x of XT){const a=[...new Set(Array.from({length:7},(_,j)=>putY(markMove(x,j))))];ar.push(a);xc+=a.length;}
 let maxMagnitude=0;const capY=[],external=new Map();
 for(const y of YT){let cap=17;
   for(let j=0;j<7;j++){const x=markMove(y,reverseOp[j]);maxMagnitude=Math.max(maxMagnitude,...x.map(Math.abs));if(x.every(v=>v!==0))continue;let k=x.join(',');if(xs.has(k)||omitted.has(k))continue;
      if(!external.has(k)){let type=rationalType(x),w=WEIGHTS[type];if(!w)throw Error('unknown outside '+k+' type '+type);external.set(k,w);}
      cap-=external.get(k)[j];}
   if(cap<0)throw Error('negative remainder');capY.push(cap);}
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

function rankStar(detH,goal,limit=100000,higher=[],lower=[],mixed=false){
const above=new Set(higher),below=new Set(lower),forbidden=new Set([...higher,...lower]);
const P=[...exceptional.values()].filter(M=>M[0]*M[3]-M[1]*M[2]===detH),X=P.length,idx=new Map(P.map((M,i)=>[M.join(','),i]));
const OT=[],oi=new Int32Array(X).fill(-1);function inv(M){return normalizeM([M[3],-M[1],-M[2],M[0]])}function D(M){return normalizeM([M[0],-M[1],-M[2],M[3]])}
for(let i=0;i<X;i++)if(oi[i]<0){const ids=[...new Set([P[i],inv(P[i]),D(P[i]),D(inv(P[i]))].map(M=>idx.get(M.join(','))))];if(ids.some(j=>j===undefined))throw Error('symmetry');for(const j of ids)oi[j]=OT.length;OT.push(ids);}const YT=[],yi=new Map();function yid(M){const k=M.join(',');if(!yi.has(k)){yi.set(k,YT.length);YT.push(M);}return yi.get(k);}const ar=P.map(M=>[...new Set(Array.from({length:7},(_,j)=>yid(markMove(M,j))))]),Y=YT.length;
const capY=[];for(const M of YT){let sum=17;for(let j=0;j<7;j++){const m=markMove(M,reverseOp[j]);if(idx.has(m.join(','))||!m.includes(0))continue;const w=WEIGHTS[rationalType(m)];if(!w)throw Error('exterior');sum-=w[j];}if(sum<0)throw Error('overload');capY.push(sum);}
const stars=[],ss=new Set();for(const M of P)for(const ops of [[0,2,3,4],[0,1,5,6]]){let m=ops.map(j=>markMove(M,j));if(!mixed&&m.some(([a,b,c,d])=>c===0&&a===d))continue;if(forbidden.has(M.join(','))||m.some(y=>below.has(y.join(','))))continue;m=m.filter(y=>!above.has(y.join(',')));let ids=m.map(y=>idx.get(y.join(',')));if(ids.includes(undefined))continue;let q=[...new Set(ids.map(i=>oi[i]))].sort((a,b)=>a-b);const k=q.join(',');if(!ss.has(k)){ss.add(k);stars.push(q);}}
function flow(gone){
const N=X+Y+2,S=N-2,T=N-1,A=2*(X+Y+7*X)+10,H=new Int32Array(N).fill(-1),to=new Int32Array(A),nx=new Int32Array(A),cap=new Uint8Array(A);let ptr=0;
function edge(i,j,c){to[ptr]=j;cap[ptr]=c;nx[ptr]=H[i];H[i]=ptr++;to[ptr]=i;nx[ptr]=H[j];H[j]=ptr++;}
let req=0;for(let i=0;i<X;i++)if(!(gone>>BigInt(oi[i])&1n)){edge(S,i,goal);req+=goal;for(const j of ar[i])edge(i,X+j,255);}
for(let j=0;j<Y;j++)edge(X+j,T,capY[j]);
let val=0;const lev=new Int32Array(N),cur=new Int32Array(N),queue=new Int32Array(N);
while(true){lev.fill(-1);lev[S]=0;let l=0,h=1;queue[0]=S;while(l<h){let u=queue[l++];for(let e=H[u];e>=0;e=nx[e])if(cap[e]&&lev[to[e]]<0){lev[to[e]]=lev[u]+1;queue[h++]=to[e];}}if(lev[T]<0)break;
cur.set(H);function send(u,v){if(u===T)return v;for(let e=cur[u];e>=0;e=nx[e]){cur[u]=e;if(cap[e]&&lev[to[e]]===lev[u]+1){let k=send(to[e],Math.min(v,cap[e]));if(k){cap[e]-=k;cap[e^1]+=k;return k;}}cur[u]=nx[e];}return 0;}let inc;while((inc=send(S,goal)))val+=inc;}
if(val===req){
 for(let i=0;i<X;i++)if(!(gone>>BigInt(oi[i])&1n)){let total=0;for(let e=H[i];e>=0;e=nx[e])if((e&1)===0)total+=cap[e^1];if(total!==goal)throw Error('selected source underfunded');}
 for(let j=0;j<Y;j++){let total=0;for(let e=H[X+j];e>=0;e=nx[e])if((e&1)===1)total+=cap[e];if(total>capY[j])throw Error('selected target overloaded');}
 return null;
 }const set=new Set();for(let i=0;i<X;i++)if(lev[i]>=0)set.add(oi[i]);return {set,def:req-val};}
let nodes=0,passes=0,deep=0,counter=null;const visited=new Set();function prove(gone,depth){if(visited.has(gone))return true;visited.add(gone);nodes++;deep=Math.max(deep,depth);if(nodes>limit){counter={limit};return false;}let q=flow(gone);if(q===null){passes++;return true;}let cand=stars.filter(s=>s.every(j=>q.set.has(j)));if(!cand.length){const amt=[...q.set].flatMap(j=>OT[j]);counter={def:q.def,words:amt.length,set:amt.length<=60?amt.map(i=>P[i]):[],depth};return false;}cand.sort((a,b)=>a.length-b.length);const selected=cand[0];for(let j of selected)if(!prove(gone|(1n<<BigInt(j)),depth+1))return false;return true;}
let initial=0n;for(const k of forbidden){const i=idx.get(k);if(i!==undefined)initial|=1n<<BigInt(oi[i]);}const ok=prove(initial,0);return {detH,goal,X,Y,orbits:OT.length,stars:stars.length,ok,nodes,passes,deep,counter};}
function positiveUnit(){
const U=new Map([...exceptional].filter(([k,M])=>M[0]*M[3]-M[1]*M[2]===1)),seen=new Set(['1,0,0,1']),labels=new Map(),levels=[];let fr=[[1,0,0,1]];
for(let d=0;d<=9;d++){
 const allowed=new Map();for(const M of fr){let k=normalizeM(M).join(',');if(U.has(k))allowed.set(k,U.get(k));}
 const omit=new Set([...U.keys()].filter(k=>!allowed.has(k))),a=patch(allowed,43,omit);levels.push({d,allowed:allowed.size,deficit:a.deficit,targets:a.Y});
 const nx=[];for(const[a,b,c,d]of fr)for(const M of [[b,-a,d,-c],[-b,a,-d,c],[a,b+a,c,d+c],[a,b-a,c,d-c]]){let k=M.join(',');if(!seen.has(k)){seen.add(k);nx.push(M)}}fr=nx;
}return levels;
}
const groups=new Map();for(const[k,M]of exceptional){const d=Math.abs(M[0]*M[3]-M[1]*M[2]);if(!groups.has(d))groups.set(d,new Map());groups.get(d).set(k,M);}
const unrestricted=[];for(const[d,P]of [...groups].sort((x,y)=>x[0]-y[0]))if(d>=7){const a=patch(P,43,new Set());if(a.deficit||a.unsupplied)throw Error('unrestricted determinant failure '+d);unrestricted.push({det:d,sources:P.size,targets:a.Y,tokens:a.objective});}
const rankCuts=[];for(let h=2;h<=6;h++)for(const v of [h,-h]){const a=rankStar(v,43,5000);if(!a.ok)throw Error('predecessor-star test failed '+v);rankCuts.push(a);}
const D=[1,0,0,-1],J=[0,1,1,0],fixed=[[D],[1,3,4].map(j=>markMove(D,j)),[3,4,5,6].map(j=>markMove(J,j))].map(g=>g.map(M=>M.join(',')));
const negativeUnit=[];for(let k=0;k<=3;k++){
 const high=k===3?[]:fixed.slice(0,k).flat(),other=k===3?fixed.flat():fixed.slice(k+1).flat(),a=rankStar(-1,43,1000,high,other);
 if(!a.ok)throw Error('negative unit case '+k);negativeUnit.push(a);
}
const posUnit=positiveUnit();for(const x of posUnit)if(x.deficit)throw Error('positive unit case '+x.d);
const Uplus=[...exceptional.values()].filter(M=>M[0]*M[3]-M[1]*M[2]===1),need=new Set(Uplus.flatMap(M=>[M.join(','),M.map(v=>-v).join(',')]));let fr=[[1,0,0,1]],visited=new Set(['1,0,0,1']);
for(let d=0;d<=9;d++){for(const M of fr)need.delete(M.join(','));const next=[];for(const[a,b,c,d]of fr)for(const M of [[b,-a,d,-c],[-b,a,-d,c],[a,b+a,c,d+c],[a,b-a,c,d-c]]){let s=M.join(',');if(!visited.has(s)){visited.add(s);next.push(M);}}fr=next;}
if(need.size)throw Error('unseen signed integral unit cases');
const Id=[1,0,0,1],Srot=markMove(Id,1),posFixed=[[Id],[1,3,4].map(j=>markMove(Id,j)),[3,4,5,6].map(j=>markMove(Srot,j))].map(g=>g.map(M=>M.join(','))),mixedUnit=[];
for(let k=0;k<=3;k++){const high=k===3?[]:posFixed.slice(0,k).flat(),other=k===3?posFixed.flat():posFixed.slice(k+1).flat(),a=rankStar(1,43,1000,high,other,true);if(!a.ok)throw Error('mixed positive unit case '+k);mixedUnit.push(a);}
return {mixedUnit,mixedUnitDepthBlocks:posFixed,demand:43,capacity:17,ordinarySourceTypes:observed.size,ordinaryMaximumTarget:maxDemand,unrestricted,rankCuts,positiveUnit:posUnit,negativeUnit,knownDepthBlocks:fixed};

}
const actual=verify();
const recorded=JSON.parse(readFileSync(new URL('./zero-mask-actual-ranks-results.json',import.meta.url),'utf8'));
if(JSON.stringify(actual)!==JSON.stringify(recorded))throw Error('finite rank certificate mismatch');
console.log(JSON.stringify({ordinaryTypes:actual.ordinarySourceTypes,unrestrictedDeterminants:actual.unrestricted.length,signedPredecessorNetworks:actual.rankCuts.length,positiveUnitRanks:actual.positiveUnit.length,negativeUnitCases:actual.negativeUnit.map(r=>r.nodes),mixedPositiveUnitCases:actual.mixedUnit.map(r=>r.nodes),demand:actual.demand,capacity:actual.capacity},null,2));
