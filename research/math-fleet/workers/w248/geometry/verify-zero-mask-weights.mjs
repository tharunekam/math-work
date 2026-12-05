import {readFileSync} from 'node:fs';
const expected=JSON.parse(readFileSync(new URL('./zero-mask-weighted-results.json',import.meta.url),'utf8'));
const baseline=JSON.parse(readFileSync(new URL('./zero-mask-all-levels-results.json',import.meta.url),'utf8'));
const verified=(got,want,msg)=>{if(JSON.stringify(got)!==JSON.stringify(want))throw Error(msg);};
function rationalAllocation(){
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
function patch(P,need){
 const XT=[...P.values()].sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]||x[3]-y[3]),xs=new Map(XT.map((x,i)=>[x.join(','),i])),YT=[],ys=new Map(),ar=[];
 function putY(y){let k=y.join(',');if(!ys.has(k)){ys.set(k,YT.length);YT.push(y);}return ys.get(k)}
 let xc=0;for(const x of XT){const a=[...new Set(Array.from({length:7},(_,j)=>putY(markMove(x,j))))];ar.push(a);xc+=a.length;}
 let maxMagnitude=0;const capY=[],external=new Map();
 for(const y of YT){let cap=17;
   for(let j=0;j<7;j++){const x=markMove(y,reverseOp[j]);maxMagnitude=Math.max(maxMagnitude,...x.map(Math.abs));if(x.every(v=>v!==0))continue;let k=x.join(',');if(xs.has(k))continue;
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
const groupByDet=new Map();
for(const[k,M]of exceptional){const d=Math.abs(M[0]*M[3]-M[1]*M[2]);if(!groupByDet.has(d))groupByDet.set(d,new Map());groupByDet.get(d).set(k,M);}
const special=new Map([[1,34],[2,37],[3,40],[4,42],[5,42],[6,41]]),groups=[];
for(const[d,points]of [...groupByDet].sort((a,b)=>a[0]-b[0])){
 const need=special.get(d)??43,a=patch(points,need);
 if(a.deficit||a.unsupplied||a.objective!==a.required)throw Error('target load or source failure at absolute determinant '+d);
 const plus=[...points.values()].filter(M=>M[0]*M[3]-M[1]*M[2]>0).length;
 if(2*plus!==points.size)throw Error('unbalanced determinant signs at '+d);
 groups.push({det:d,sources:points.size,each:need,positive:plus,targets:a.Y,external:a.external,objective:a.objective});
}
const pos=[...exceptional.values()].filter(M=>M[0]*M[3]-M[1]*M[2]===1),wanted=new Set(pos.flatMap(M=>[M.join(','),M.map(x=>-x).join(',')]));let frontier=[[1,0,0,1]],reached=new Set(['1,0,0,1']),radii=[];
while(wanted.size){
 const d=radii.length;let hits=0;for(const M of frontier)if(wanted.delete(M.join(',')))hits++;radii.push(hits);
 if(!wanted.size)break;if(d>=9)throw Error('missing signed unimodular class');
 const next=[];for(const[a,b,c,d]of frontier)for(const M of [[b,-a,d,-c],[-b,a,-d,c],[a,a+b,c,c+d],[a,b-a,c,d-c]]){const key=M.join(',');if(!reached.has(key)){reached.add(key);next.push(M);}}
 frontier=next;
}
return {groups,positiveUnitSignedRadius:radii,absoluteLoss:groups.reduce((s,g)=>s+(43-g.each)*g.sources,0),sources:groups.reduce((s,g)=>s+g.sources,0),targets:groups.reduce((s,g)=>s+g.targets,0),numTokens:groups.reduce((s,g)=>s+g.objective,0)};

}
function finitePatch(p,integerRows,table){const iv=new Int32Array(p);iv[1]=1;for(let i=2;i<p;i++)iv[i]=p-Math.floor(p/i)*iv[p%i]%p;
function normcode(a,b,c,d){a=(a%p+p)%p;b=(b%p+p)%p;c=(c%p+p)%p;d=(d%p+p)%p;let h,k,u,v,w;if(a){h=iv[a];k=0;u=b;v=c;w=d;}else if(b){h=iv[b];k=1;u=a;v=c;w=d;}else if(c){h=iv[c];k=2;u=a;v=b;w=d;}else if(d){h=iv[d];k=3;u=a;v=b;w=c;}else throw Error('singular zero');
return 4*((u*h%p*p+v*h%p)*p+w*h%p)+k;}
function decode(z){const k=z%4,raw=(z-k)/4,w=raw%p,r=(raw-w)/p,v=r%p,u=(r-v)/p;return k===0?[1,u,v,w]:k===1?[u,1,v,w]:k===2?[u,v,1,w]:[u,v,w,1];}
function moves([a,b,c,d]){return [normcode(a,b,c,d),normcode(-c,-d,a,b),normcode(b,-a,d,-c),normcode(a,b+a,c,d+c),normcode(a,b-a,c,d-c),normcode(a+c,b+d,c,d),normcode(a-c,b-d,c,d)];}
const valuePoints=[p,0,1,p-1,2,p-2],imap=new Int16Array(p+1).fill(-1);valuePoints.forEach((v,i)=>imap[v]=i);
const WT=new Map();for(const[k,v]of Object.entries(table)){let i=0;for(const t of k.split(','))i=7*i+Number(t)+1;WT.set(i,v);}
function typeRow([a,b,c,d]){let type=0;for(let x of valuePoints){let z=x===p?a:(a*x+b)%p,u=x===p?c:(c*x+d)%p;let e=imap[u?z*iv[u]%p:p];type=7*type+e+1;}let row=WT.get(type);if(!row)throw Error('unknown ordinary finite source for p='+p);
return row;}
const sources=new Map(),needs=[];const score=d=>({1:34,2:37,3:40,4:42,5:42,6:41}[d]??43);for(let m of integerRows){const k=normcode(...m);const d=Math.abs(m[0]*m[3]-m[1]*m[2]),w=score(d);if(!sources.has(k)){sources.set(k,sources.size);needs.push(w)}else{const i=sources.get(k);needs[i]=Math.min(needs[i],w)}}
const ys=new Map(),ars=[];let edges=0;for(let k of sources.keys()){let a=[...new Set(moves(decode(k)))].map(y=>{if(!ys.has(y))ys.set(y,ys.size);return ys.get(y)});ars.push(a);edges+=a.length;}
const external=new Map(),capY=new Uint8Array(ys.size),rev=[0,1,2,4,3,6,5];let YN=0;
for(let y of ys.keys()){let incoming=moves(decode(y)),room=17;
  for(let j=0;j<7;j++){let k=incoming[rev[j]];if(sources.has(k))continue;let m=decode(k);if(!m.includes(0))continue;let row=external.get(k);if(!row){row=typeRow(m);external.set(k,row);}room-=row[j];}
  if(room<0)throw Error('negative finite reserve');capY[YN++]=room;}
const X=sources.size,Y=ys.size,N=X+Y+2,S=N-2,T=N-1,E=2*(X+Y+edges)+10,head=new Int32Array(N).fill(-1),to=new Int32Array(E),next=new Int32Array(E),cap=new Uint8Array(E);let ptr=0;
function edge(i,j,c){to[ptr]=j;cap[ptr]=c;next[ptr]=head[i];head[i]=ptr++;to[ptr]=i;next[ptr]=head[j];head[j]=ptr++;}
for(let i=0;i<X;i++){edge(S,i,needs[i]);for(let j of ars[i])edge(i,X+j,needs[i]);}for(let j=0;j<Y;j++)edge(X+j,T,capY[j]);
const levels=new Int32Array(N),current=new Int32Array(N),queue=new Int32Array(N);let objective=0,rounds=0;
for(;;){levels.fill(-1);levels[S]=0;let l=0,h=1;queue[0]=S;while(l<h){let u=queue[l++];for(let e=head[u];e>=0;e=next[e])if(cap[e]&&levels[to[e]]<0){levels[to[e]]=levels[u]+1;queue[h++]=to[e];}}if(levels[T]<0)break;
current.set(head);function send(u,flow){if(u===T)return flow;for(let e=current[u];e>=0;e=next[e]){current[u]=e;if(cap[e]&&levels[to[e]]===levels[u]+1){let ret=send(to[e],Math.min(flow,cap[e]));if(ret){cap[e]-=ret;cap[e^1]+=ret;return ret;}}current[u]=next[e];}return 0;}
let v;while((v=send(S,86)))objective+=v;rounds++;}
let missing=0;for(let i=0;i<X;i++){let sum=0;for(let e=head[i];e>=0;e=next[e])if(e%2===0)sum+=cap[e^1];if(sum!==needs[i])missing++;}
for(let j=0;j<Y;j++){let sum=0;for(let e=head[X+j];e>=0;e=next[e])if(e%2)sum+=cap[e];if(sum>capY[j])throw Error('finite load failure');}
return {p,sources:X,targets:Y,outside:external.size,objective,required:needs.reduce((s,a)=>s+a,0),missing,rounds};}
const rational=rationalAllocation();verified(rational,expected.rational,'rational weighted allocations');
const pList=baseline.accidental.primes.filter(p=>p<101).concat(baseline.modularTests.left.map(r=>r[0]));
verified(pList,expected.fields.map(r=>r.p),'all modular patches accounted for');
function finiteInputs(){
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

return {matrices:[...exceptional.values()],table:WEIGHTS};
}
const inputs=finiteInputs(),arg=process.argv[2],run=arg===undefined?pList:[Number(arg)];
for(const p of run){
 const want=expected.fields.find(r=>r.p===p);if(!want)throw Error('not a modular patch');
 const got=finitePatch(p,inputs.matrices,inputs.table);verified(got,want,'finite weighted patch at '+p);
 if(p>=43&&(got.objective!==got.required||got.missing))throw Error('missing above cutoff');}
console.log(JSON.stringify({rationalGroups:rational.groups.length,fullRationalSupply:rational.numTokens,scalarDirectionDefect:rational.absoluteLoss,fieldsReplayed:run.length,largestObservedInsufficientBase:41},null,2));
