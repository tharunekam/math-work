export function replayFast(b,n,meta,hooks={}){
 const {instructions:code,units:table,roots:shapes,retained}=b;
 function assert(c,m){if(!c)throw Error(m);}
 function varint(a,s){let v=0n;for(let i=0;i<10;i++){assert(s.p<a.length,'short varint');const byte=a[s.p++];v+=BigInt(byte&127)<<(7n*BigInt(i));if(byte<128)return v;}throw Error('overlong varint');}
 const head=[];for(let i=0;i<=n;i++){let v=0;for(let j=5;j>=0;j--)v=v*256+table[6*i+j];head.push({start:v%131072,shape:Math.floor(v/131072)%16384,pos:Math.floor(v/2147483648)});}
 const cat=[];for(let i=n-1;i>=0;i--){let s={p:head[i].shape},m=shapes[s.p++],d=Number(varint(shapes,s)),edges=shapes[s.p++],old=d?cat[i+d]:[0,0];assert(old&&m>=old.length&&m<=21,'dictionary parent');let g=Array.from({length:m},(_,i)=>old[i]||0);for(let e=0;e<edges;e++){let u=shapes[s.p++],v=shapes[s.p++];assert(v<u&&u<m&&!(g[u]&(1<<v)),'dictionary edge');g[u]|=1<<v;g[v]|=1<<u;}assert(s.p===head[i+1].shape,'dictionary boundary');cat[i]=g;}assert(cat[n-1].length===2&&cat[n-1].every(x=>!x),'bad final root');
 const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;},stats={blocks:0,nodes:0,ordinary:0,high:0,boundary:0,local:0,external:0,positiveEdges:0,pruneVisits:0,maximumBlock:0,maximumDepth:0};
 function getField(bytes, bit, width) {
    let value=0n;
    for (let k=0;k<width;k++) value|=BigInt((bytes[(bit+k)>>>3]>>>((bit+k)&7))&1)<<BigInt(k);
    return value;
  }
  const lookup=BigInt('0x'+meta.tagLookup);
  function action(position, s) {
    const idx=Number(getField(b.tags,5*position,5));
    return idx===31 ? code[s.p++] : Number((lookup>>BigInt(6*idx))&63n);
  }
  function embed(small,g,id) {
    assert(small&&small.length<=g.length,'embedding size');
    assert(id>=0n && id<BigInt(meta.masks),'embedding index');
    const row=getField(b.entries,30*Number(id),30);
    const part0=getField(b.first,50*Number(row&511n),50);
    const part1=getField(b.middle,25*Number((row>>9n)&2047n),25);
    const part2=getField(b.last,30*Number(row>>20n),30);
    const mask=part0|(part1<<50n)|(part2<<75n);
    const im=small.map((_,i)=>i^Number((mask>>BigInt(5*i))&31n));
    if (hooks.embedding) hooks.embedding(small,g,im,Number(id));
    assert(im.every(i=>i>=0&&i<g.length)&&new Set(im).size===im.length,'bounded injection');
    assert((im[0]===0&&im[1]===1)||(im[0]===1&&im[1]===0),'marked orientation');
    for(let i=0;i<small.length;i++)for(let j=0;j<small.length;j++)if(small[i]&(1<<j)){
      assert(g[im[i]]&(1<<im[j]),'positive physical edge');stats.positiveEdges++;
    }
  }
  function children(g,p,long){if(hooks.board)hooks.board(g,p,long);const m=g.length,d=g.map(pop),hi=d.reduce((h,v,i)=>h|(v>=4?1<<i:0),0),need=(p<2?2:3)-d[p];assert(p<m&&need>0&&(p<2||(d[0]===2&&d[1]===2)),'unready pivot');function elim(a,t,first=null){function walk(v,seen,left){stats.pruneVisits++;let row=a[v]&~seen;if(first!==null&&v===p)row&=first;if(left===1){t&=~row;return;}while(row&&t){let u=31-Math.clz32(row),z=1<<u;row^=z;walk(u,seen|z,left-1);}}for(let L of long?[3,7,15]:[3,7])if(t)walk(p,1<<p,L);return t;}
 let mask=0;for(let x=2;x<m;x++)if(x!==p&&!(g[p]&(1<<x))&&!(d[x]>=3&&(g[x]&(3|hi))))mask|=1<<x;mask=elim(g,mask);let classes=[],by=new Map();for(let x=2;x<m;x++)if(mask&(1<<x)){if(!by.has(g[x])){by.set(g[x],[]);classes.push(by.get(g[x]));}by.get(g[x]).push(x);}if(hooks.classes)hooks.classes(classes,need);const out=[];function add(a,x){let z=a.slice();if(x===z.length)z.push(0);z[p]|=1<<x;z[x]|=1<<p;return z;}function next(k,old,missing){if(k<classes.length){for(let q=0;q<=Math.min(missing,classes[k].length);q++)next(k+1,[...old,...classes[k].slice(0,q)],missing-q);return;}if(m+missing>21)return;let a=g,past=0;for(let x of old){if(past&&!elim(a,1<<x,past))return;a=add(a,x);past|=1<<x;}while(missing-->0)a=add(a,a.length);out.push(a);}next(0,[],need);return out;}
 const proven=[];for(let i=0;i<n;i++){let p=0,s={p:head[i].start},cache=new Map();
 function verify(g,depth){assert(depth<=19,'depth');stats.maximumDepth=Math.max(stats.maximumDepth,depth);stats.nodes++;let local=p++,tag=action(head[i].pos+local,s);if(tag===23){let prior=i-Number(varint(code,s));assert(proven[prior]&&cat[prior].length===g.length&&g.every((v,j)=>v===cat[prior][j]),'boundary mismatch');stats.boundary++;}else if(tag===24||tag===25){let delta=Number(varint(code,s)),rank=varint(code,s);if(tag===24){assert(delta>0&&delta<=local&&cache.has(local-delta),'local forward reference');embed(cache.get(local-delta),g,rank);stats.local++;}else{assert(delta>0&&proven[i-delta],'global forward reference');embed(cat[i-delta],g,rank);stats.external++;}}else if(tag===22){assert(g.some(r=>pop(r)>=4&&g.some((u,j)=>pop(u)>=4&&(r&(1<<j)))),'false high closure');stats.high++;}else{assert(tag<53&&(tag%32)<21,'bad literal');stats.ordinary++;for(let child of children(g,tag%32,tag>=32))verify(child,depth+1);}let absolute=head[i].pos+local;if(retained[absolute>>>3]&(1<<(absolute%8)))cache.set(local,g);}
 verify(cat[i],1);assert(p===head[i+1].pos-head[i].pos&&s.p===head[i+1].start,'wrong unit boundary');proven[i]=true;stats.maximumBlock=Math.max(stats.maximumBlock,p);stats.blocks++;}
 return stats;
}
