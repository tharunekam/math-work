const pc273=new Uint8Array(8192);for(let i=1;i<8192;i++)pc273[i]=1+pc273[i&(i-1)];const lowMasks273=[0,1,2].map(w=>Array.from({length:8192},(_,i)=>i).filter(i=>pc273[i]<=w));
function markedData(words,flags,start,end,fn){
 const n=15,triples=[],idx=Array.from({length:n},()=>Array(n));let np=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){idx[a][b]=idx[b][a]=np++;for(let c=b+1;c<n;c++)triples.push([a,b,c]);}
 let last=-1,D,co,t,pairN;
 for(let ii=start;ii<end;ii++){const[pid,a,b,da,db,e13]=flags[ii];if(pid!==last){last=pid;D=new Int8Array(n);co=new Int8Array(105);pairN=new Int32Array(105);let count=0;for(let z=0;z<455;z++)if(words[pid*456+z]===49){const [x,y,w]=triples[z];D[x]++;D[y]++;D[w]++;for(const [u,v,k] of [[x,y,w],[x,w,y],[y,w,x]]){co[idx[u][v]]++;pairN[idx[u][v]]|=1<<k;}count++;}if(count!==273)throw Error('wrong input size');}
 if(D[a]!==da||D[b]!==db||co[idx[a][b]]!==10)throw Error('flag mismatch');const Q=Array.from({length:n},(_,v)=>v).filter(v=>v!==a&&v!==b),C=Q.map(v=>(pairN[idx[a][b]]>>v)&1),upper=[],mu=Q.map(v=>D[v]);
 for(let u=0;u<13;u++)for(let v=0;v<u;v++)upper.push((C[u]||C[v]?10:9)-co[idx[Q[u]][Q[v]]]);
 fn(ii,e13,Q,C,upper,mu,pairN,idx);
 }}
function screen273(C,V,mu,E){
 const maxe=3-E,maxw=2-E,count=pc273;const e=new Int8Array(13),lim=new Int8Array(78),r=new Int8Array(13),opp=new Int16Array(13),need=new Int8Array(13),stats={weak:0,search:0};
 for(const mask of lowMasks273[maxw]){const w=count[mask];stats.weak++;let k=0,strongOut=0;for(let u=0;u<13;u++){const weak=(mask>>u)&1,improved=!C[u]&&!weak&&1+E+w>=2;need[u]=(C[u]?80:82)-mu[u]-(2-weak)-(C[u]?3:(improved?5:6));if(improved)strongOut++;for(let v=0;v<u;v++)lim[k++]=2+((weak||((mask>>v)&1))?1:0);}
 const lower=132-E+strongOut;let result;const seen=new Set;
 function dfs(left,packed){
 if(seen.has(packed))return false;seen.add(packed);stats.search++;
 r.fill(0);opp.fill(0);let k=0,total=0,neg=0;
 for(let u=0;u<13;u++)for(let v=0;v<u;v++,k++){const bare=V[k]+e[u]+e[v],cap=Math.min(lim[k],bare);if(bare<0){if(-bare>left)return false;neg=(1<<u)|(1<<v);}if(bare<lim[k]){opp[u]|=1<<v;opp[v]|=1<<u;}total+=cap;r[u]+=cap;r[v]+=cap;}
 let pick=neg||8191,violate=neg!==0,forced=0;
 for(let u=0;u<13;u++){const loss=need[u]+e[u]-r[u];if(loss<=0)continue;if(!left)return false;violate=true;const options=opp[u];if(!options)return false;if(loss>left){forced|=1<<u;continue;}const opts=options|(1<<u);if(count[opts]<count[pick])pick=opts;}
 if(count[forced]>left)return false;if(forced)pick=forced&-forced;
 if(total<lower){violate=true;if(total+left*12<lower)return false;}
 if(!violate){result=[mask,Array.from(e),total,Array.from(r)];return true;}
 if(left===0)return false;
 let active=0;for(let u=0;u<13;u++)if(opp[u])active|=1<<u;pick&=active;while(pick){const b=pick&-pick,q=31-Math.clz32(b);pick^=b;e[q]++;const ok=dfs(left-1,packed+(1<<(2*q)));e[q]--;if(ok)return true;}return false;}
 if(dfs(maxe,0))return {stats,result};
 }
 return {stats,result:null};
}
function allCut(words,flags,start,end,E){const rows=[],stats={flags:0,weak:0,search:0,survive:0,old:{}};markedData(words,flags,start,end,(i,d,Q,C,V,mu)=>{const x=screen273(C,V,mu,E);stats.flags++;stats.weak+=x.stats.weak;stats.search+=x.stats.search;if(x.result){rows.push([i,x.result]);stats.survive++;}(stats.old[d]||=[0,0])[x.result?1:0]++;});return{stats,rows};}
function strongTwo(words,flags,ids){
 const out=[];
 for(const id of ids)markedData(words,flags,id,id+1,(i,old,Q,C,V,mu,pn,idx)=>{
 let valid=0,colourable=0,ss=[];const oct=[];
 for(let u=0;u<13;u++)for(let v=0;v<u;v++)for(let w=0;w<v;w++)if((pn[idx[Q[u]][Q[v]]]>>Q[w])&1)oct.push([u,v,w]);
 const pidx=(u,v)=>{const a=Math.max(u,v),b=Math.min(u,v);return a*(a-1)/2+b;};
 for(let extra=-1;extra<13;extra++){
 const cap=new Int8Array(78),slack=new Int8Array(13);let total=0,k=0,bad=false;
 for(let u=0;u<13;u++){slack[u]=mu[u]+2+(C[u]?3:5)-(C[u]?80:82)-(u===extra);for(let v=0;v<u;v++,k++){cap[k]=Math.min(2,V[k]+(u===extra)+(v===extra));if(cap[k]<0)bad=true;total+=cap[k];}}
 for(let u=0;u<13;u++)for(let v=0;v<u;v++){slack[u]+=cap[pidx(u,v)];slack[v]+=cap[pidx(u,v)];}
 if(bad||total<133||slack.some(v=>v<0))continue;valid++;
 const forced=(u,v)=>cap[pidx(u,v)]===2&&(!slack[u]||!slack[v]);
 const adj=new Int16Array(13);let rr=0;for(const [u,v,w] of oct)if(forced(u,v)&&forced(v,w)&&forced(u,w)){rr++;for(const [a,b] of [[u,v],[u,w],[v,w]]){adj[a]|=1<<b;adj[b]|=1<<a;}}
 const colours=new Int8Array(13).fill(-1);let paths=0,atleast=false;
 function extend(mask){paths++;if(!mask){atleast=true;return true;}let best=-1,allow=7;
 for(let u=0;u<13;u++)if(mask>>u&1){let opts=7;for(let x=adj[u]&~mask;x;x&=x-1)opts&=~(1<<colours[31-Math.clz32(x&-x)]);if(!opts)return false;if(best<0||pc273[opts]<pc273[allow]||pc273[opts]===pc273[allow]&&pc273[adj[u]]>pc273[adj[best]]){best=u;allow=opts;}}
 for(let b=0;b<3;b++)if(allow>>b&1){colours[best]=b;if(extend(mask^(1<<best)))return true;}colours[best]=-1;return false;}
 let clique=null;for(let a=0;a<13;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){const z=[a,b,c,d];if(z.every((u,i)=>z.slice(0,i).every(v=>adj[u]>>v&1)))clique=z;}const good=extend(8191);if(good)colourable++;ss.push([extra,total,Array.from(slack),rr,paths,good,clique]);
 }
 out.push([id,valid,colourable,ss]);});
 return out;
}
module.exports={strongTwo};
