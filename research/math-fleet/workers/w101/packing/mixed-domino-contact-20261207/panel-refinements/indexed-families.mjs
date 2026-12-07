function readBelow(bytes,limit){const a=[];let m=0n,v=0n,h=0n,cap=1n<<BigInt(limit);for(const b of bytes){v|=BigInt(b&127)<<h;if(b&128){h+=7n;continue;}m+=v;if(m>=cap)break;a.push(m);v=h=0n;}return a;}
function makeDatabase(raw,geo,n){const a=readBelow(raw,n),known=new Set(a),newSet=new Set(geo.map(q=>BigInt("0x"+q[0])).filter(m=>m<(1n<<BigInt(n))&&!known.has(m)));const novel=[...newSet].sort((a,b)=>a<b?-1:a>b?1:0);const masks=[...a,...novel],hi=a.length;
const words=Array.from({length:5},()=>new Uint32Array(masks.length)),counts=new Uint8Array(masks.length),peaks=new Uint8Array(masks.length),sides=new Uint16Array(masks.length),pop=new Uint8Array(256),area=Array.from({length:20},()=>new Uint32Array(256));
for(let b=1;b<256;b++){const v=b&-b,j=Math.log2(v);pop[b]=pop[b-v]+1;for(let i=0;i<20;i++){const k=8*i+j+1;area[i][b]=area[i][b-v]+k*(k+1);}}
for(let i=0;i<masks.length;i++){let m=masks[i],j=0,c=0,A=0;while(m){const v=Number(m&0xffffffffn);words[j][i]=v;for(let t=0;t<4;t++){const b=(v>>>(t*8))&255;c+=pop[b];A+=area[4*j+t][b];}m>>=32n;j++;}
const s=Math.sqrt(A);if(!Number.isInteger(s))throw Error('invalid square area');counts[i]=c;peaks[i]=(j-1)*32+32-Math.clz32(words[j-1][i]);sides[i]=s;}
const buckets=new Map;for(let i=0;i<masks.length;i++){const tag=words[0][i]&65535;if(!buckets.has(tag))buckets.set(tag,[]);buckets.get(tag).push(i);}return {masks,words,peaks,counts,sides,hi,novel:novel.length,pop,buckets};
}
function searchRange(db,limit,threshold,first,end){
const {masks,words:w,peaks,counts,sides,hi,pop}=db,targets=new Map,fullAreas=new Map,prefix=[];
for(let n=0;n<=limit;n++){prefix[n]=(1n<<BigInt(n))-1n;if(!n)continue;const t=n*(n+1)*(n+2)/3;fullAreas.set(t,n);for(let s=2;s*s<t;s+=2){const a=t-s*s;if(!targets.has(a))targets.set(a,[]);targets.get(a).push([n,s]);}}
const short=new Map,full=[],stats=[],byN=new Map;let nodeCount=0,pairCount=0;
const same=(a,b)=>!!((w[0][a]&w[0][b])|(w[1][a]&w[1][b])|(w[2][a]&w[2][b])|(w[3][a]&w[3][b])|(w[4][a]&w[4][b]));
for(let ai=first;ai<Math.min(end,db.novel);ai++){const id=hi+ai,all=[];
 const available=(~w[0][id])&65535;let tag=available;for(;;){const group=db.buckets.get(tag);if(group)for(const j of group)if(!same(id,j))all.push(j);if(!tag)break;tag=(tag-1)&available;}
 const before=nodeCount,pBefore=pairCount,stack=[id];
 function visit(used,words,card,pk,area,list,cap){
  let any=words.slice();for(const j of list)if(peaks[j]<=cap)for(let t=0;t<5;t++)any[t]|=w[t][j];
  let missed=0,upper=cap;for(let l=0;l<cap;l++){if((any[l>>5]&(1<<(l&31)))===0&&++missed>threshold){upper=l;break;}}
  if(upper<pk)return;
  for(let p=0;p<list.length;p++){
   const i=list[p];if(peaks[i]>upper)continue;
   const high=Math.max(pk,peaks[i]),cc=card+counts[i],A=area+sides[i]**2,m=used|masks[i];stack.push(i);nodeCount++;
   const n0=fullAreas.get(A);if(n0!==undefined&&n0<=upper&&prefix[n0]===m)full.push([n0,stack.map(z=>masks[z].toString(16))]);
   for(const [n,s] of targets.get(A)||[]){if(n<high||n>upper||n-cc>threshold)continue;
    const residual=prefix[n]^m;if(!residual||residual.toString(2).length>=s)continue;
    if(!short.has(residual))short.set(residual,[n-cc,n,s,residual.toString(16),stack.map(z=>masks[z].toString(16))]);
    const key=stack.length+'/'+n;if(!byN.has(key)||n-cc<byN.get(key))byN.set(key,n-cc);}
   const tail=[];for(let z=p+1;z<list.length;z++){pairCount++;const j=list[z];if(peaks[j]<=upper&&!same(i,j))tail.push(j);}
   if(tail.length)visit(m,words.map((v,t)=>v|w[t][i]),cc,high,A,tail,upper);stack.pop();
  }
 }
 visit(masks[id],w.map(q=>q[id]),counts[id],peaks[id],sides[id]**2,all,limit);
 stats.push([ai,masks[id].toString(16),all.length,nodeCount-before,pairCount-pBefore]);
}
return {first,end:Math.min(end,db.novel),threshold,limit,eligible:masks.length,novel:db.novel,nodes:nodeCount,pairs:pairCount,complete:full,partners:[...short.values()],minima:[...byN],stats};
}
export { makeDatabase, searchRange };
