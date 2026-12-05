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
function decorated(m,mode='full') {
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
 const ext=Y.map(M=>{const out=[];for(let j=0;j<7;j++){const o=reverseOp[j],r=raw(M,o),sign=r.find(v=>v)<0?1:0,x=markMove(M,o);if(pi.has(x.join(','))||!x.includes(0))continue;let mask=0;for(let e=0;e<4;e++)if(!x[e])mask|=1<<e;out.push([o,sign,mask,WEIGHTS[rationalType(x)][j]]);}return out;});
 const za=group.map(M=>M.reduce((z,x,j)=>z+(!x?(1<<j):0),0));
 function room(y,g){let rem=17;for(const[o,s,zm,w]of ext[y])if(za[move[14*g+2*o+s]]&zm)rem-=w;if(rem<0)throw Error('ordinary overload');return rem;}
 const roots=[];for(let u=0;u<m;u++)if(mode==='full'&&mod(u*u*h)===1)roots.push(u);
 const seq=[],arcs=[],cost=[],tid=new Map();let coherent=0;
 for(let i=0;i<P.length;i++){const M=P[i],sm=M.reduce((z,x,j)=>z+(!x?(1<<j):0),0),same=new Set(roots.map(u=>ix.get(key(M.map(x=>u*x)))));
   for(let g=0;g<group.length;g++){if(!(za[g]&sm))continue;if(mode!=='full'){const[a,b,c,d]=M,[aa,bb,cc,dd]=group[g];if((d*aa-c*bb-b*cc+a*dd)%(mode==='nine'?3:m)!==0)continue;}if(same.has(g)){coherent++;continue;}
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
const expected=JSON.parse(readFileSync(new URL('./zero-mask-crt-results.json',import.meta.url),'utf8'));
function compare(x,y,key){if(JSON.stringify(x)!==JSON.stringify(y))throw Error('mismatch at '+key);}
const actual={ordinaryLocal:[],firstOrder:[]};
for(let m=2;m<=13;m++){const probe=decorated(m);for(let d=1;d<=6;d++)for(let h of [d,-d]){const row=probe(h);if(row.unfunded&&!row.restricted?.ok)throw Error('full local case '+m+','+h);actual.ordinaryLocal.push(row);}}
for(let p of [3,5,7,11,13]){const probe=decorated(p,'tangent');for(let d=1;d<=6;d++)for(let h of [d,-d])if(Array.from({length:p},(_,i)=>i).some(i=>(i*i*h%p+p)%p===1)){const row=probe(h);if(row.unfunded&&(p!==3||h!==1))throw Error('first tangent case '+p+','+h);actual.firstOrder.push(row);}}
actual.threeOneExtraDigit=decorated(9,'nine')(1);actual.threeLastDigit=decorated(3,'last3')(1);if(actual.threeOneExtraDigit.unfunded||!actual.threeLastDigit.restricted.ok)throw Error('unsettled three-adic case');
compare(actual,expected,'complete recorded CRT graph family');
console.log(JSON.stringify({localCases:actual.ordinaryLocal.length,tangentCases:actual.firstOrder.length,extraDigitSupply:actual.threeOneExtraDigit.flow,lastDigitNodes:actual.threeLastDigit.restricted.nodes},null,2));
