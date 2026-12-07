function directLifts(Eolds,directions,oldH,target,start=0,stop=directions.length,record=()=>{}){
 const n=11,N=2048,F=N-1,pop=new Uint8Array(N);
 for(let i=1;i<N;i++)pop[i]=1+pop[i&(i-1)];
 const bitIndex=b=>31-Math.clz32(b),bits=m=>{const a=[];for(;m;m&=m-1)a.push(bitIndex(m&-m));return a;};
 const bySize=Array.from({length:N},(_,m)=>{const group=Array.from({length:12},()=>[]);for(let w=m;;w=(w-1)&m){group[pop[w]].push(w);if(!w)break;}return group;});
 const pairs=[];for(let a=0;a<11;a++)for(let b=0;b<a;b++)pairs.push(1<<a|1<<b);
 const pid=new Int8Array(N).fill(-1);pairs.forEach((p,i)=>pid[p]=i);
 const info=new Map();function parentInfo(oldId){
 if(info.has(oldId))return info.get(oldId);
 const T=Eolds[oldId],K=Math.ceil(T.length/32),all=new Uint32Array(K).fill(0xffffffff);if(T.length%32)all[K-1]=2**(T.length%32)-1;
 const P=T.map(t=>bits(t).map(i=>pid[t^(1<<i)])),sets=pairs.map(()=>new Uint32Array(K));
 P.forEach((v,j)=>v.forEach(p=>sets[p][j>>5]|=1<<(j&31)));
 const own=new Uint32Array(N*K);own.set(all);
 for(let m=1;m<N;m++){const bit=m&-m,r=m^bit;for(let k=0;k<K;k++){let val=own[r*K+k];for(let b=r;b;b&=b-1)val&=~sets[pid[bit|(b&-b)]][k];own[m*K+k]=val;}}
 const p={T,K,all,P,sets,own};info.set(oldId,p);return p;
 }
 const stats={orientations:0,eligible:0,admitted:0};
 for(const {i:oldId,R} of directions.slice(start,stop)){
 const {T,K,all,P,sets,own}=parentInfo(oldId),Tmap=new Set(T),holes=[];
 for(let t=0;t<N;t++)if(pop[t]===3&&!Tmap.has(t)&&bits(t).every(v=>(R[v]&(t^(1<<v)))!==(t^(1<<v))))holes.push(t);
 if(holes.length!==oldH)throw Error("wrong input direction");
 const destDegree=R.map(m=>pop[m]),newH=target-124-oldH,budget=55-target+T.length-newH;
 const front=Array.from({length:11},()=>new Uint32Array(K)),incoming=new Uint32Array(N*K),weights=new Uint8Array(N);incoming.set(all);
 T.forEach((t,j)=>{for(const v of bits(t))if(R[v]&(t^(1<<v)))front[v][j>>5]|=1<<(j&31);});
 for(let m=1;m<N;m++){const b=m&-m,v=bitIndex(b),r=m^b;weights[m]=weights[r]+destDegree[v];for(let k=0;k<K;k++)incoming[m*K+k]=incoming[r*K+k]&~front[v][k];}
 const layers=Array.from({length:newH+1},()=>new Uint32Array(K)),mark=[];
 for(let I=0;I<N;I++)for(let d=0;d<=11;d++)if(weights[I]+d*(d-1)/2===budget){
 for(const O of bySize[F^I][d]){stats.eligible++;
 for(let k=0;k<K;k++)layers[0][k]=incoming[I*K+k]&own[O*K+k];let seen=null,allowed=null;
 function save(){const sorted=mark.slice().sort((a,b)=>a-b);let key=0;for(const v of sorted)key=key*64+v;if(!seen)seen=new Set();if(seen.has(key))return;seen.add(key);stats.admitted++;
 const rr=R.map((m,i)=>m|(I>>i&1?N:0)).concat(O);record({R:rr,H:holes.concat(sorted.map(i=>N|pairs[i]))});}
 function fill(from){if(mark.length===newH){save();return;}if(!allowed){allowed=pairs.map((m,j)=>{const [a,b]=bits(m);
 return (O&m)!==m&&(!(I>>a&1)||!(R[a]>>b&1))&&(!(I>>b&1)||!(R[b]>>a&1))?j:-1;}).filter(j=>j>=0);}
 for(let p=from;p<allowed.length;p++){const j=allowed[p];if(mark.includes(j))continue;mark.push(j);fill(p+1);mark.pop();}}
 function cover(level){const S=layers[level];let tri=-1;for(let k=0;k<K;k++)if(S[k]){tri=(k<<5)+bitIndex(S[k]&-S[k]);break;}
 if(tri<0){fill(0);return;}if(level===newH)return;
 for(const edge of P[tri]){const child=layers[level+1],sub=sets[edge];for(let k=0;k<K;k++)child[k]=S[k]&~sub[k];mark.push(edge);cover(level+1);mark.pop();}}
 cover(0);
 }}
 stats.orientations++;
 }
 return stats;
}
module.exports={directLifts};
