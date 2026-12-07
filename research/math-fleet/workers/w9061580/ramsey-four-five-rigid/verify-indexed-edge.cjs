'use strict';
const {count,vertices,subgraph,maps,inputs,catalogData,prepare,variance,physical}=require('./verify-minimum-deficit.cjs');
const {cornerDomain}=require('./verify-marked-corner.cjs');

// A catalogue bucket stores the forty R-by-W incidences in base 256.
function geometryIndex(A,B,D,a){
 const g=A[a],u=g.findIndex(m=>count(m)===1),z=vertices(g[u])[0],R=1023^(1<<u|1<<z),rGraph=subgraph(g,R),rSig=D.label(g,R),buckets=new Map,rcache=new Map,wcache=new Map;
 function key(k,g){let e=0;for(let i=1;i<g.length;i++)for(let j=0;j<i;j++)e+=((g[i]>>j)&1)*2**(i*(i-1)/2+j);return k+':'+e}
 for(const [k,codes]of D.ix){if(!k.startsWith(rSig+':'))continue;const sig=k.split(':')[1],wg=subgraph(B[Math.floor(codes[0]/8192)],8191^(codes[0]%8192)),words=new Set;
  for(const code of codes){const F=B[Math.floor(code/8192)],r=code%8192,w=8191^r,wv=vertices(w),rv=vertices(r),rg=subgraph(F,r),wg0=subgraph(F,w),kr=key('',rg),kw=key(sig,wg0);
   if(!rcache.has(kr))rcache.set(kr,maps(rg,rGraph));if(!wcache.has(kw))wcache.set(kw,maps(wg0,wg));
   for(const rp of rcache.get(kr)){const pos=wv.map(j=>rv.reduce((x,i,h)=>x|((F[i]>>j&1)<<rp[h]),0));
    for(const wp of wcache.get(kw)){let word=0;for(let j=0;j<5;j++)word+=pos[j]*2**(8*wp[j]);words.add(word)}
   }
  }
  buckets.set(sig,{wg,words:[...words]})
 }
 return buckets
}
function frameIndex(buckets){
 const index=new Map;for(const [k,{wg,words}]of buckets){const root=new Map;for(let word of words){let v=root;for(let j=0;j<5;j++){const b=word%256;word=Math.floor(word/256);if(j===4){v.set(b,1);break}let nx=v.get(b);if(!nx)v.set(b,nx=new Map);v=nx}}index.set(k,{wg,root,size:words.length})}return index
}
function fastOne(A,B,D,idx,a,b,range=null,minVariance=null){
 const P=prepare(A[a],B[b],D);P.cornerIndex=D.cornerIndex;P.triangleGate=D.triangleGate;const s=optimizedSolver(P),{ta,tb}=P,u=P.A.findIndex(m=>count(m)===1),z=vertices(P.A[u])[0],R=1023^(1<<u|1<<z),ri=vertices(R);
 const stats={rows:0,bucketLeaves:0,eligibleCores:0,eligibleFrames:0};
 for(let S=0;S<8192;S++)if(tb.pop[S]===8&&D.labeled[1].has(tb.enc[S])){
  const n=stats.rows++;if(range&&(n<range[0]||n>=range[1]))continue;const W=8191^S,bucket=idx.get(D.label(P.B,W));if(!bucket)continue;
  const wi0=vertices(W),mp=maps(bucket.wg,subgraph(P.B,W))[0],wi=mp.map(i=>wi0[i]),cw=Array(5),set=ri.map(i=>new Set(P.rows[i].map(m=>m&W))),zOpts=new Map;
  for(const m of P.rows[z]){const sub=m&S;if(tb.edges[sub]||tb.pop[sub]!==14-tb.edges[S])continue;
   if(minVariance){let f=4+(tb.pop[sub]-2)**2;for(let q=S;q;q&=q-1){const bit=q&-q,j=31-Math.clz32(bit);f+=(tb.pop[P.B[j]&S]+Number((m&bit)!==0)-3)**2}if(f<minVariance)continue}
   const w=m&W;if(!zOpts.has(w))zOpts.set(w,[]);zOpts.get(w).push(m)}
  if(minVariance!==null&&!zOpts.size)continue;const zPrefix=[];if(minVariance!==null){zPrefix.push(new Set([0]));let mask=0;for(let j=0;j<5;j++){mask|=1<<wi[j];zPrefix.push(new Set([...zOpts.keys()].map(w=>w&mask)))}}
  const tables=wi.map(j=>{const allowed=new Int16Array(256);allowed.fill(-1);for(const c of P.cols[j]){if(c>>u&1)continue;let p=0;for(let l=0;l<ri.length;l++)p|=((c>>ri[l])&1)<<l;allowed[p]=c}return allowed});
  function walk(node,depth,zword){if(depth===5){stats.bucketLeaves++;let zw=0;const rowW=Array(10).fill(0);for(let j=0;j<5;j++){if(cw[j]>>z&1)zw|=1<<wi[j];for(const i of ri)rowW[i]|=((cw[j]>>i)&1)<<wi[j]}const opt=zOpts.get(zw);if(!opt||ri.some((i,l)=>!set[l].has(rowW[i])))return;rowW[z]=zw;stats.eligibleCores++;for(const xz of opt){stats.eligibleFrames++;s.accept({u,z,R,S,W,xz,rowW})}return}
   const j=wi[depth],mask=tables[depth];for(const [packed,nxt] of node){const c=mask[packed];if(c<0)continue;let good=true;for(let l=0;l<depth;l++){const k=wi[l],e=P.B[j]>>k&1,z0=c&cw[l];if(ta.pop[z0]>(e?4:6)-count(P.B[j]&P.B[k])||(e?ta.edges[z0]>0:ta.ind3[1023&~(c|cw[l])])){good=false;break}}if(good){const zw=zword|((c>>z&1)<<j);if(zPrefix.length&&!zPrefix[depth+1].has(zw))continue;cw[depth]=c;walk(nxt,depth+1,zw)}}
  }walk(bucket.root,0,0)
 }
 return{root:[a,b],D:2*P.t-30-variance(P.A),geometry:stats,search:s.out}
}

// Compute common forced bits once per recursion node.
function checkRows(P,rd,cd,out,gate=null){
 const rows=Array(10).fill(0);function visit(open,cols,live){out.nodes++;if(!open){out.physicalLeaves++;if(physical(rows,P.A,P.B))out.solutions++;return}
  const ons=Array(10).fill(0),offs=Array(10).fill(0);for(let b=0;b<13;b++){let all=1023,any=0;for(const c of cols[b]){all&=c;any|=c}for(let x=all&open;x;x&=x-1)ons[31-Math.clz32(x&-x)]|=1<<b;for(let x=open&~any;x;x&=x-1)offs[31-Math.clz32(x&-x)]|=1<<b}let best=-1,choices=null;for(let q=open;q;q&=q-1){const i=31-Math.clz32(q&-q),on=ons[i],off=offs[i];
   const opt=rd[i].filter(m=>(m&on)===on&&!(m&off));if(!opt.length)return;if(choices===null||opt.length<choices.length){best=i;choices=opt}}
  for(const m of choices){let next=live;if(gate){const k=gate.I.indexOf(best);if(k>=0){const want=gate.encode(m,gate.J);next=live.filter(p=>((p>>(k*gate.width))&gate.mask)===want);if(!next.length)continue}}const nc=cols.map((ys,j)=>ys.filter(c=>(c>>best&1)===(m>>j&1)));if(nc.some(a=>!a.length))continue;rows[best]=m;visit(open^(1<<best),nc,next)}
 }visit(1023,cd,gate?.patterns)
}

// Pairwise compatibility masks depend only on a physical column and its known opposite.
function optimizedSolver(P){
 const {A,B,rows,cols,ta,tb}=P,u=A.findIndex(m=>count(m)===1),z=vertices(A[u])[0],R=1023^(1<<u|1<<z),ri=vertices(R),rowSets=rows.map(rs=>new Set(rs)),colSets=cols.map(cs=>new Set(cs)),cross=Array.from({length:13},()=>Array.from({length:13},()=>new Map));
 let whichS=-1,ref=null,core,wi,si,lookup;
 const out={frames:0,fullFrames:0,postUnion:0,nodes:0,physicalLeaves:0,solutions:0};
 function allows(x,y,adj,lim,U,t){const m=x&y;return t.pop[m]<=lim&&(adj?t.edges[m]===0:!t.ind3[U&~(x|y)])}
 function bits(b,w,c){const cache=cross[b][w];let ret=cache.get(c);if(ret)return ret;const e=B[b]>>w&1,t=(e?4:6)-count(B[b]&B[w]),cs=cols[b];ret=new Uint32Array(Math.ceil(cs.length/32));for(let i=0;i<cs.length;i++)if((cs[i]>>u&1)&&allows(cs[i],c,e,t,1023,ta))ret[i>>5]|=1<<(i%32);cache.set(c,ret);return ret}
 function setup(F){const {W,S,rowW}=F;if(S!==whichS){whichS=S;si=vertices(S);wi=vertices(W);lookup=new Map}const cw=Array(13).fill(0),cd=Array(13);
 for(const w of wi){let c=0;for(let i=0;i<10;i++)c|=((rowW[i]>>w)&1)<<i;cw[w]=c;if(!colSets[w].has(c))return null;cd[w]=[c]}
 for(let l=0;l<wi.length;l++)for(let j=0;j<l;j++){const w=wi[l],k=wi[j],e=B[w]>>k&1;if(!allows(cw[w],cw[k],e,(e?4:6)-count(B[w]&B[k]),1023,ta))return null}
 for(const b of si){const arrays=wi.map(w=>bits(b,w,cw[w])),groups=[[],[]];for(let i=0;i<arrays[0].length;i++){let m=arrays[0][i];for(let j=1;j<arrays.length;j++)m&=arrays[j][i];for(;m;m&=m-1){const c=cols[b][32*i+31-Math.clz32(m&-m)];groups[c>>z&1].push(c)}}if(!groups[0].length&&!groups[1].length)return null;cd[b]=groups}return cd}
 function rowLookup(xz,W){if(lookup.has(xz))return lookup.get(xz);const list=[];for(const a of ri){const e=A[a]>>z&1,t=(e?3:5)-count(A[a]&A[z]),groups=new Map;for(const m of rows[a])if(allows(m,xz,e,t,8191,tb)){const w=m&W;let item=groups.get(w);if(!item)groups.set(w,item={ms:[],lo:80,hi:0});item.ms.push(m);item.lo=Math.min(item.lo,tb.edges[m]);item.hi=Math.max(item.hi,tb.edges[m])}list[a]=groups}lookup.set(xz,list);return list}
 return {out,accept:F=>{out.frames++;if(ref!==F.rowW){ref=F.rowW;core=setup(F)}if(!core||!rowSets[z].has(F.xz))return;out.fullFrames++;const cd=core.slice(),rd=Array(10),{S,xz,W,rowW}=F;for(const b of si){cd[b]=cd[b][xz>>b&1];if(!cd[b].length)return}const r=rowLookup(xz,W);let lo=tb.edges[S]+tb.edges[xz],hi=lo;rd[u]=[S];rd[z]=[xz];for(const a of ri){const item=r[a].get(rowW[a]);if(!item)return;rd[a]=item.ms;lo+=item.lo;hi+=item.hi}if(90-2*P.t<lo||90-2*P.t>hi)return;out.postUnion++;const tr=P.triangleGate?P.triangleGate(P,rd,cd):{rows:rd,cols:cd};if(!tr)return;if(P.triangleGate)out.triangleFrames=(out.triangleFrames||0)+1;if(!P.cornerIndex)checkRows(P,tr.rows,tr.cols,out);else {const o=cornerDomain(P,F,tr.rows,tr.cols,P.cornerIndex);if(o){out.cornerFrames=(out.cornerFrames||0)+1;checkRows(P,o.rows,o.cols,out,o.gate)}}}}
}
if(require.main===module){
 const [A,B]=inputs(),D=catalogData(A,B),args=process.argv.slice(2).map(Number),a=args.shift()??44;
 const ix=frameIndex(geometryIndex(A,B,D,a));
 for(const b of args.length?args:[4430]){
  const result=fastOne(A,B,D,ix,a,b);
  if(result.search.solutions!==0)throw Error('Physical witness found');
  console.log(JSON.stringify(result));
 }
}
module.exports={geometryIndex,frameIndex,fastOne};
