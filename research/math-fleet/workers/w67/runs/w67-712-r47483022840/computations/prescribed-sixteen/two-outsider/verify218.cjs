"use strict";
const pc12=Array.from({length:4096},(_,i)=>i.toString(2).replace(/0/g,'').length);
const pc13=x=>{let n=0;while(x){x&=x-1;n++}return n};
function data13(word){
 const V=13,mask=Array(V*V).fill(0),p=Array(V).fill(0);let ptr=0,q=0;
 for(let i=0;i<V;i++)for(let j=i+1;j<V;j++)for(let k=j+1;k<V;k++)if(word[ptr++]==='1'){q++;p[i]++;p[j]++;p[k]++;for(let [a,b,c] of [[i,j,k],[i,k,j],[j,k,i]]){mask[a*V+b]|=1<<c;mask[b*V+a]|=1<<c;}}
 if(ptr!==word.length)throw Error('invalid order-13 bit word');return {p,q,mask};
}
function seeds13(M,fn){
 const {p,q,mask}=M,pu=218-q,alpha=179-q,n=13;
 for(let v=0;v<13;v++){const W=Array.from({length:13},(_,i)=>i).filter(x=>x!==v),pW=W.map(x=>p[x]);const L=W.map((x,i)=>W.reduce((d,y,j)=>d|(((mask[13*x+y]>>v)&1)<<j),0));
 const oldDeg=W.map((x,i)=>W.map((y,j)=>pc13(mask[13*x+y])));if(oldDeg.some(r=>r.some(c=>c>8)))continue;
 function independentExists(cand,need){if(need===0)return true;while(pc12[cand]>=need){const b=cand&-cand,i=31-Math.clz32(b);cand-=b;if(independentExists(cand&~L[i],need-1))return true;}return false}
 if(!independentExists(4095,alpha))continue;
 const dp=new Int16Array(4096),incident=new Uint16Array(4096);dp[0]=0;
 for(let y=1;y<4096;y++){let b=y&-y,i=31-Math.clz32(b),r=y-b,hit=L[i]&r;if(dp[r]<0||(hit&(hit-1))||(incident[r]&hit)){dp[y]=-1;continue}
 dp[y]=dp[r]+(hit?1:0);incident[y]=incident[r]|(hit?(b|hit):0);}
 for(let pv=44;pv<=45;pv++){let f=pv-p[v];if(f<0||f>12)continue;
 for(let C=0;C<=2;C++){let h=92-pu-pv-C,aa=179-(218-pv);if(h<0||h>6||f+C>10)continue;
 for(let Y=0;Y<4096;Y++){if(pc12[Y]!==alpha+h||dp[Y]!==h)continue;
 const endpoints=incident[Y],free=4095^endpoints;let rest=free;
 while(true){const T=rest|endpoints;
 if(pc12[T]===aa+h&&(!(C===2)||pc12[4095^(T|Y)]>=f)&&(!(C===1)||pc12[4095^(T&Y)]>=f)){
 const deg=W.map((_,i)=>48+((endpoints>>i)&1)-((Y>>i)&1)-((T>>i)&1)-pW[i]);
 if(deg.every(x=>x>=0&&x<=12))fn({M,W,v,Y,T,f,C,h,endpoints,degree:deg,L,oldDeg,pv,pu});}
 if(rest===0)break;rest=(rest-1)&free;
 }
 }}}
 }
}function tryLink(c,stats,onGraph,limit){
 const {M,W,v,Y,T,f,C,h,endpoints,degree,L,oldDeg}=c;
 const ix=Array.from({length:13},()=>[]),rows=Array.from({length:13},()=>[]),keys=[],dom=[];
 for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){const e=keys.length;ix[i][j]=ix[j][i]=e;rows[i].push(e);rows[j].push(e);keys.push([i,j]);
 let d=3;if(j===12){
  if((C===2&&((Y|T)>>i&1))||(C===1&&((Y&T)>>i&1)))d&=1;
  const cv=pc13(M.mask[13*W[i]+v])+1+((Y>>i)&1);if(cv>10)return;if(cv===10)d&=1;
 }else{
  const hole=(Y>>i&1)&&(Y>>j&1)&&(L[i]>>j&1);
  if(hole)d&=2;else if(((T>>i&1)&&(T>>j&1))||oldDeg[i][j]>=8)d&=1;
 }if(!d)return;dom.push(d);}
 const ord=[...W,v],target=[...degree,f],trip=[];
 for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)for(let k=j+1;k<13;k++)
  if((M.mask[13*ord[i]+ord[j]]>>ord[k])&1)trip.push([ix[i][j],ix[i][k],ix[j][k]]);
 function rec(d){
  if(++stats.nodes>limit)throw Error('link node limit');
  let ch=true;while(ch){ch=false;
   for(let i=0;i<13;i++){let n=0,m=0;for(const k of rows[i]){if(d[k]===2)n++;if(d[k]&2)m++}
    if(n>target[i]||m<target[i])return;
    if(n===target[i]||m===target[i])for(const k of rows[i])if(d[k]===3){d[k]=n===target[i]?1:2;ch=true}
   }
   for(const [x,y,z] of trip){if(d[x]===2&&d[y]===2&&d[z]===2)return;
    if(d[x]===2&&d[y]===2&&d[z]===3){d[z]=1;ch=true}
    if(d[x]===2&&d[z]===2&&d[y]===3){d[y]=1;ch=true}
    if(d[y]===2&&d[z]===2&&d[x]===3){d[x]=1;ch=true}
   }
  }
  let pos=-1,best=100;for(let i=0;i<13;i++){let free=rows[i].filter(k=>d[k]===3);if(free.length&&free.length<best){best=free.length;pos=free[0]}}
  if(pos<0){stats.graphs++;onGraph(c,d,keys);return}
  for(const m of [1,2]){const a=d.slice();a[pos]=m;rec(a)}
 }rec(dom);
}function elementaryCertificate(c){
 const {M,W,v,Y,T,f,C,h,endpoints,degree,L,oldDeg}=c;const n=13,deg=[...degree,f];
 const yes=Array.from({length:n},()=>new Set()),no=Array.from({length:n},()=>new Set());
 const mark=(a,i,j)=>{a[i].add(j);a[j].add(i)};
 for(let i=0;i<12;i++){
  const val=pc13(M.mask[13*W[i]+v])+1+((Y>>i)&1);
  if(val>10)return ['outside pair degree',i];
  if(val===10||((C===2)&&((Y|T)>>i&1))||((C===1)&&((Y&T)>>i&1)))mark(no,i,12);
  for(let j=0;j<i;j++){
   const hole=Boolean(Y>>i&1)&&Boolean(Y>>j&1)&&Boolean(L[i]>>j&1);
   if(hole)mark(yes,i,j);else if(((T>>i&1)&&(T>>j&1))||oldDeg[i][j]>=8)mark(no,i,j);
  }
 }
 let rounds=0;
 while(true){let nSym=0;for(let i=0;i<n;i++){
  const minimum=yes[i].size,maximum=12-no[i].size;
  if(minimum>deg[i]||maximum<deg[i])return ['row degree',i,rounds,deg[i],minimum,maximum];
  if(minimum===deg[i]||maximum===deg[i]){
   const next=minimum===deg[i]?no:yes;
   for(let j=0;j<n;j++)if(i!==j&&!no[i].has(j)&&!yes[i].has(j)){mark(next,i,j);nSym++;}
  }
 }
 const orig=[...W,v];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  if(!(M.mask[13*orig[i]+orig[j]]>>orig[k]&1))continue;
  const ps=[[i,j],[j,k],[k,i]],cnt=ps.filter(([a,b])=>yes[a].has(b)).length;
  if(cnt===3)return ['triangle',i,j,k,rounds];
  if(cnt===2){for(const [a,b]of ps)if(!yes[a].has(b)&&!no[a].has(b)){mark(no,a,b);nSym++}}
 }
 rounds++;if(!nSym)return ['unresolved'];
 }
}
const fs=require('node:fs'),zlib=require('node:zlib');
const files=process.argv.slice(2);if(files.length!==2)throw Error('supply E174.txt and E173.gz');
const expected=[138,13577],flagCounts=[312,126],out=[];
for(let tier=0;tier<2;tier++){
 const raw=fs.readFileSync(files[tier]),words=(tier?zlib.gunzipSync(raw):raw).toString('utf8').trim().split(/\s+/);
 if(words.length!==expected[tier])throw Error('wrong roster size');
 const stats={words:words.length,flags:0,nodes:0,graphs:0},certificates=[];
 for(let id=0;id<words.length;id++){const M=data13(words[id]);if(M.q!==174-tier)throw Error('wrong edge count');
  seeds13(M,c=>{if(tier&&c.pv!==45)return;stats.flags++;tryLink(c,stats,()=>{},10000000);
   const cert=elementaryCertificate(c);if(cert[0]!=='row degree')throw Error('missing degree contradiction');certificates.push([id,c.v,c.Y,c.T,c.C,c.pv,...cert]);});}
 if(stats.graphs||stats.flags!==flagCounts[tier])throw Error('incomplete contradiction sweep');
 out.push({stats,certificates});
}
console.log(JSON.stringify(out));