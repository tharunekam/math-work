// Exact fixed residue cell search with 32-bit sparse bitsets. Run: node fixed-cell-cover.js 1 3 193
function fixedCover(core,s0,t0,N) {
 const pairs=[];for(let s=2;s<=N;s++)if(s%6===s0)for(let t=2;t<=N;t++)if(t%6===t0)pairs.push([s,t]);
 const W=Math.ceil(pairs.length/32), masks=new Map();
 for(const p of core){let a=0,b=1,v=[];do{v.push(a);let c=(a+b)%p;a=b;b=c}while(a!==0||b!==1);const bins=Array.from({length:p},()=>new Uint32Array(W));for(let k=0;k<pairs.length;k++){let [s,t]=pairs[k],x=v[s%v.length],y=v[t%v.length];bins[(x+y*y)%p][k>>>5]|=1<<(k&31)}const ms=[];for(let r=0;r<p;r++){const ix=[],val=[];for(let w=0;w<W;w++)if(bins[r][w]){ix.push(w);val.push(bins[r][w])}if(ix.length)ms.push({r,ix:Uint32Array.from(ix),val:Uint32Array.from(val)})}masks.set(p,ms)}
 const pc=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
 function hit(a,m){let z=0;for(let i=0;i<m.ix.length;i++)z+=pc(a[m.ix[i]]&m.val[i]);return z}
 let nodes=0, solution=null;
 function search(a,pr,size,chosen){nodes++;if(size===0){solution=chosen.slice();return true}let upper=0,hs=[],ms=[];
  for(let p of pr){let h=masks.get(p).map(m=>hit(a,m));let m=Math.max(...h);upper+=m;hs.push(h);ms.push(m)}
  if(upper<size)return false;
  let slack=upper-size,k=-1,best=Infinity;
  for(let i=0;i<pr.length;i++){let c=0;for(const h of hs[i])if(h>=ms[i]-slack)c++;if(c<best||(c===best&&ms[i]>ms[k])){k=i;best=c}}
  if(k<0)return false;
  const q=pr[k],rest=pr.filter(p=>p!==q),m=masks.get(q),choices=hs[k].map((h,j)=>[h,j]).filter(([h])=>h>=ms[k]-slack).sort((a,b)=>b[0]-a[0]);
  for(const [h,j] of choices){let b=a.slice();for(let i=0;i<m[j].ix.length;i++)b[m[j].ix[i]]&=~m[j].val[i];chosen.push([q,m[j].r]);if(search(b,rest,size-h,chosen))return true;chosen.pop()}return false
 }
 const active=new Uint32Array(W).fill(0xffffffff);if(pairs.length%32)active[W-1]=0xffffffff>>>(32-pairs.length%32);
 const cover=search(active,core,pairs.length,[]);return {s0,t0,N,pairs:pairs.length,nodes,cover,solution}
}
const core=[3,5,7,11,13,17,19,23,29,31,41,47,53,61,71,83,107,109,127,167,181,211,223,241,271,281,379,383,421,449,503,541,631,641,769,811,863,911,1009,1087,1103,1427];
console.log(JSON.stringify(fixedCover(core,...process.argv.slice(2).map(Number)),null,2));
// receipt: {"s0":1,"t0":3,"N":193,"pairs":1024,"nodes":20,"cover":true,"solution":[[3,0],[19,17],[7,2],[5,4],[11,6],[17,16],[23,5],[31,5],[29,6],[13,12],[47,12],[61,57],[211,62],[41,20],[107,99],[53,5],[421,392],[1103,1047],[109,15]]}
