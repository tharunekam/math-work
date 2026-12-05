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

function accidentalPrimes(){
const closer=step(outer).map(x=>x.split('/').map(Number)),Yset=new Map();for(const x of exceptional.values())for(let j=0;j<7;j++){const y=markMove(x,j);Yset.set(y.join(','),y)}
const images=new Set();for(const[a,b,c,d]of Yset.values())for(const[u,v]of closer)images.add(reduced(a*u+b*v,c*u+d*v));
const primes=new Set(),absValues=new Set();for(const image of images){const [a,b]=image.split('/').map(Number);for(const[u,v]of closer){const j=Math.abs(a*v-b*u);if(j>0)absValues.add(j);}}
for(let j of absValues){for(let k=2;k*k<=j;k++){if(j%k)continue;if(k>=17)primes.add(k);while(j%k===0)j/=k}if(j>=17)primes.add(j);}
return {points:closer.length,images:images.size,targets:Yset.size,values:absValues.size,max:Math.max(...absValues),primes:[...primes].sort((a,b)=>a-b)};
}
function remainingPrimes(primes){
const Yset=new Map();for(const x of exceptional.values())for(let j=0;j<7;j++){const y=markMove(x,j);Yset.set(y.join(','),y)}
const YY=[...Yset.values()];function modInverses(p){const inv=new Int32Array(p);inv[1]=1;for(let i=2;i<p;i++)inv[i]=p-Math.floor(p/i)*inv[p%i]%p;return inv;}
function codeMod(M,p,iv){let q=new Array(4);for(let i=0;i<4;i++)q[i]=((M[i]%p)+p)%p;
let k=0;while(k<4&&q[k]===0)k++;if(k===4)return -1;const h=iv[q[k]];let out=0;for(let i=0;i<4;i++)if(i!==k)out=p*out+q[i]*h%p;return 4*out+k;}
const factor=new Set(),value=new Set(),ext=new Set(),used=new Set();
for(const y of YY)for(let j=0;j<7;j++){const x=markMove(y,reverseOp[j]),key=x.join(',');if(used.has(key))continue;used.add(key);
if(!x.includes(0)){for(let a of x)if(a)value.add(Math.abs(a));continue;}if(exceptional.has(key))continue;
const[a,b,c,d]=x;for(const[u,v]of sourcePairs)ext.add(reduced(a*u+b*v,c*u+d*v));}
for(let el of ext){const[a,b]=el.split('/').map(Number);for(let[u,v]of sourcePairs){let k=Math.abs(a*v-b*u);if(k)value.add(k);}}
for(let j of value){for(let k=2;k*k<=j;k++){if(j%k)continue;if(k>=17)factor.add(k);while(j%k===0)j/=k}if(j>=17)factor.add(j);}
const left=[];for(let p of primes){if(p<101)continue; if(factor.has(p)){left.push([p,'contact']);continue;}let iv=modInverses(p),seen=new Set(),fail=false;for(let x of YY){let k=codeMod(x,p,iv);if(seen.has(k)){fail=true;break}seen.add(k);}if(fail)left.push([p,'collision']);}
return {contact:[...factor].sort((a,b)=>a-b),left};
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
const sources=new Map();for(let m of integerRows){const k=normcode(...m);if(!sources.has(k))sources.set(k,sources.size);}
const ys=new Map(),ars=[];let edges=0;for(let k of sources.keys()){let a=[...new Set(moves(decode(k)))].map(y=>{if(!ys.has(y))ys.set(y,ys.size);return ys.get(y)});ars.push(a);edges+=a.length;}
const external=new Map(),capY=new Uint8Array(ys.size),rev=[0,1,2,4,3,6,5];let YN=0;
for(let y of ys.keys()){let incoming=moves(decode(y)),room=43;
  for(let j=0;j<7;j++){let k=incoming[rev[j]];if(sources.has(k))continue;let m=decode(k);if(!m.includes(0))continue;let row=external.get(k);if(!row){row=typeRow(m);external.set(k,row);}room-=2*row[j];}
  if(room<0)throw Error('negative finite reserve');capY[YN++]=room;}
const X=sources.size,Y=ys.size,N=X+Y+2,S=N-2,T=N-1,E=2*(X+Y+edges)+10,head=new Int32Array(N).fill(-1),to=new Int32Array(E),next=new Int32Array(E),cap=new Uint8Array(E);let ptr=0;
function edge(i,j,c){to[ptr]=j;cap[ptr]=c;next[ptr]=head[i];head[i]=ptr++;to[ptr]=i;next[ptr]=head[j];head[j]=ptr++;}
for(let i=0;i<X;i++){edge(S,i,86);for(let j of ars[i])edge(i,X+j,86);}for(let j=0;j<Y;j++)edge(X+j,T,capY[j]);
const levels=new Int32Array(N),current=new Int32Array(N),queue=new Int32Array(N);let objective=0,rounds=0;
for(;;){levels.fill(-1);levels[S]=0;let l=0,h=1;queue[0]=S;while(l<h){let u=queue[l++];for(let e=head[u];e>=0;e=next[e])if(cap[e]&&levels[to[e]]<0){levels[to[e]]=levels[u]+1;queue[h++]=to[e];}}if(levels[T]<0)break;
current.set(head);function send(u,flow){if(u===T)return flow;for(let e=current[u];e>=0;e=next[e]){current[u]=e;if(cap[e]&&levels[to[e]]===levels[u]+1){let ret=send(to[e],Math.min(flow,cap[e]));if(ret){cap[e]-=ret;cap[e^1]+=ret;return ret;}}current[u]=next[e];}return 0;}
let v;while((v=send(S,86)))objective+=v;rounds++;}
let missing=0;for(let i=0;i<X;i++){let sum=0;for(let e=head[i];e>=0;e=next[e])if(e%2===0)sum+=cap[e^1];if(sum!==86)missing++;}
for(let j=0;j<Y;j++){let sum=0;for(let e=head[X+j];e>=0;e=next[e])if(e%2)sum+=cap[e];if(sum>capY[j])throw Error('finite load failure');}
return {p,sources:X,targets:Y,outside:external.size,objective,required:86*X,missing,rounds};}
function zeroMatch(n){const md=x=>(x%n+n)%n,key=v=>{v=v.map(md);let m=v.map(x=>md(-x));let a=v.join(','),b=m.join(',');return a<b?a:b},mat=new Map();const add=x=>mat.set(key(x),x.map(md));for(let u=1;u<n;u++){let v=1;while(v<n&&u*v%n!==1)++v;if(v===n)continue;for(let b=0;b<n;b++){add([u,b,0,v]);add([u,0,b,v]);add([0,u,-v,b]);add([b,u,-v,0]);}}
const pts=[...mat.values()],idx=new Map();const index=x=>{let q=key(x);if(!idx.has(q))idx.set(q,idx.size);return idx.get(q)};
const neighbors=pts.map(([a,b,c,d])=>[...new Set([[a,b,c,d],[b,-a,d,-c],[-c,-d,a,b],[a,a+b,c,c+d],[a,b-a,c,d-c],[a+c,b+d,c,d],[a-c,b-d,c,d]].map(index))]);
const N=2*pts.length;let pa=new Int32Array(N).fill(-1),pb=new Int32Array(idx.size).fill(-1),dist=new Int32Array(N),queue=new Int32Array(N);
function dfs(x){for(const y of neighbors[x>>1])if(pb[y]<0||(dist[pb[y]]===dist[x]+1&&dfs(pb[y]))){pa[x]=y;pb[y]=x;return true;}dist[x]=-1;return false;}
let matched=0;
while(true){dist.fill(-1);let l=0,h=0;for(let i=0;i<N;i++)if(pa[i]<0){dist[i]=0;queue[h++]=i}let reach=false;while(l<h){let x=queue[l++];for(const y of neighbors[x>>1])if(pb[y]<0)reach=true;else if(dist[pb[y]]<0){dist[pb[y]]=dist[x]+1;queue[h++]=pb[y];}}
if(!reach)break;let got=0;for(let i=0;i<N;i++)if(pa[i]<0&&dfs(i))got++;if(!got)throw Error('augment');matched+=got;}
let deficient=[];if(matched<N){let seen=new Set(),qs=[];for(let i=0;i<N;i++)if(pa[i]<0){seen.add(i);qs.push(i)}for(let j=0;j<qs.length;j++){let i=qs[j];for(let y of neighbors[i>>1])if(pb[y]>=0&&!seen.has(pb[y])){seen.add(pb[y]);qs.push(pb[y])}}deficient=[...new Set(qs.map(x=>x>>1))];let reach=new Set(deficient.flatMap(i=>neighbors[i]));if(reach.size>=2*deficient.length)throw Error('Hall extraction');return {n,z:pts.length,target:idx.size,matched,unmatched:N-matched,def:missing(pts,deficient,reach,neighbors)};}
if(matched!==N)throw Error('incomplete augmenting flow');
const hit=new Set();
for(let i=0;i<N;i++){
  const y=pa[i];
  if(y<0||!neighbors[i>>1].includes(y)||pb[y]!==i||hit.has(y))throw Error('invalid selected matching at '+n);
  hit.add(y);
}
return {n,z:pts.length,target:idx.size,matched,unmatched:0};function missing(p,d,v,nbr){return {left:d.length,closed:v.size,sample:d.slice(0,4).map(i=>p[i])}}}

const command=process.argv[2]??'all';
const requireEqual=(a,b,why)=>{if(a!==b)throw Error(why+': '+a+' != '+b)};
const witnessBalls=[];
{
 const I=[1,0,0,1],seen=new Map([[I.join(','),I]]);let frontier=[I];
 for(let d=0;d<=4;d++){
   witnessBalls.push([...seen.values()]);const nxt=[];
   for(const M of frontier)for(const j of [2,3,4]){
     const A=markMove(M,j),k=A.join(',');if(!seen.has(k)){seen.set(k,A);nxt.push(A);}
   }
   frontier=nxt;
 }
}
const integralNeighborhood=X=>new Set(X.flatMap(M=>Array.from({length:7},(_,j)=>markMove(M,j).join(','))));
const sharp=witnessBalls[3].filter(M=>M.includes(0)),other=witnessBalls[3].filter(M=>!M.includes(0));
requireEqual(witnessBalls.map(B=>B.length).join(','),'1,4,10,20,36','exact short ball sizes');
requireEqual(sharp.length,18,'integral sharp zero-entry example');
requireEqual(integralNeighborhood(sharp).size,36,'integral equality neighborhood');
requireEqual(other.length,2,'number of mixed radius-three matrices');
for(const M of other){
 if(Math.abs(M[0])!==Math.abs(M[2]))throw Error('wrong mixed incidence');
 requireEqual(integralNeighborhood(sharp.concat([M])).size,36,'single-hyperplane enlargement obstruction');
}
requireEqual(Math.max(...witnessBalls[4].flat().map(Math.abs)),4,'maximum representative entry');
const expected=JSON.parse(readFileSync(new URL('./zero-mask-all-levels-results.json',import.meta.url),'utf8'));
function checkFinite(p) {
  const result=finitePatch(p,[...exceptional.values()],WEIGHTS);
  requireEqual(result.missing,0,'unfunded sources at '+p);
  requireEqual(result.objective,result.required,'capacity at '+p);
  const row=expected.primePatches.find(r=>r.p===p);
  requireEqual(JSON.stringify(result),JSON.stringify(row),'recorded finite field result at '+p);
  return result;
}
if(command==='prime') {
  const p=Number(process.argv[3]); if(!Number.isSafeInteger(p)||p<=100||p>2083)throw Error('specify a recorded finite prime from 101 through 2083');
  console.log(JSON.stringify(checkFinite(p),null,2));
} else {
  if(command!=='all'&&command!=='classify')throw Error('usage: node verify-zero-mask-all-levels.mjs [all|classify|prime p]');
  const A=accidentalPrimes(),R=remainingPrimes(A.primes);
  requireEqual(JSON.stringify(A),JSON.stringify(expected.accidental),'rational incidences');
  requireEqual(JSON.stringify(R),JSON.stringify(expected.modularTests),'modular collision classification');
  const rows=Array.from({length:98},(_,i)=>zeroMatch(i+2));
  for(let i=0;i<rows.length;i++){
    const r=rows[i];requireEqual(JSON.stringify(r),JSON.stringify(expected.smallLevels[i]),'exact small-level result '+r.n);
    requireEqual(r.unmatched===0,r.n>=10,'small-level classification '+r.n);
  }
  for(const M of exceptional.values()){
    let d=Math.abs(M[0]*M[3]-M[1]*M[2]);for(const l of [2,3,5,7,11,13])while(d%l===0)d/=l;
    requireEqual(d,1,'exceptional determinant primes');
  }
  const required=R.left.map(x=>x[0]);requireEqual(JSON.stringify(required),JSON.stringify(expected.primePatches.map(r=>r.p)),'finite prime coverage');
  if(command==='all')for(const p of required)checkFinite(p);
  console.log(JSON.stringify({phase:command,smallLevels:rows.length,smallDeficient:rows.filter(x=>x.unmatched>0).map(r=>r.n),rationalPatchCandidates:A.primes.length,largestPossibleAccident:A.primes.at(-1),finiteFields:required.length,largestFiniteField:required.at(-1),finiteFieldsRechecked:command==='all'?required.length:0},null,2));
}
