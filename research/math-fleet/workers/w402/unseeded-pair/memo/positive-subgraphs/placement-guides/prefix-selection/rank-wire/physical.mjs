// The traversal and cycle pruning are retained from packed-images/reader.mjs.
// Each embedding is checked directly against the source's transposition tables.
export function replayFast(b,n,meta,hooks={}){
 const {instructions:code,units:table,roots:shapes,retained}=b;
 function assert(c,m){if(!c)throw Error(m);}
 function varint(a,s){let v=0n;for(let i=0;i<10;i++){assert(s.p<a.length,'short varint');const byte=a[s.p++];v+=BigInt(byte&127)<<(7n*BigInt(i));if(byte<128)return v;}throw Error('overlong varint');}
 function at(bytes,pos,width){let n=0;for(let k=0;k<width;k++)n+=(((bytes[(pos+k)>>>3]||0)>>>((pos+k)&7))&1)*2**k;return n;}
 const head=Array.from({length:n+1},(_,i)=>({start:at(table,51*i,20),shape:at(table,51*i+20,14),pos:at(table,51*i+34,17)}));
 function readWire(s){let v=0n;for(let k=0;k<10;k++){let b=at(code,s.p,8);s.p+=8;v|=BigInt(b&127)<<BigInt(7*k);if(b<128)return v;}throw Error('overlong wire integer');}
 const cat=[];for(let i=n-1;i>=0;i--){let s={p:head[i].shape},m=shapes[s.p++],d=Number(varint(shapes,s)),edges=shapes[s.p++],old=d?cat[i+d]:[0,0];assert(old&&m>=old.length&&m<=21,'dictionary parent');let g=Array.from({length:m},(_,i)=>old[i]||0);for(let e=0;e<edges;e++){let u=shapes[s.p++],v=shapes[s.p++];assert(v<u&&u<m&&!(g[u]&(1<<v)),'dictionary edge');g[u]|=1<<v;g[v]|=1<<u;}assert(s.p===head[i+1].shape,'dictionary boundary');cat[i]=g;}assert(cat[n-1].length===2&&cat[n-1].every(x=>!x),'bad final root');
 const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;},stats={blocks:0,nodes:0,ordinary:0,high:0,boundary:0,local:0,external:0,positiveEdges:0,pruneVisits:0,maximumBlock:0,maximumDepth:0};
 function getField(bytes, bit, width) {
    let value=0n;
    for (let k=0;k<width;k++) value|=BigInt((bytes[(bit+k)>>>3]>>>((bit+k)&7))&1)<<BigInt(k);
    return value;
  }
  function decode(s, model){
    let window=0;
    for(let i=0;i<model.width;i++) window=2*window+at(code,s.p+i,1);
    const [size,index]=model.slot(window);
    if(size<1||index<0||model.base+model.bits*(index+1)>8*b.tags.length)throw Error('symbol outside table');
    s.p+=size;
    return at(b.tags,model.base+model.bits*index,model.bits);
  }
  function action(s){
    const symbol=decode(s,meta.tag),tag=symbol&63,count=symbol>>>6;
    if(count===0)return [tag,null];
    assert(tag>=32&&tag<53&&count<=6,'ranks attached to invalid action');
    const words=[];
    for(let i=1;i<count;i++)words.push(decode(s,meta.rank));
    return [tag,words];
  }
  function embed(small,large,id) {
    if (!hooks.embedding) throw Error('missing matrix embedding verifier');
    hooks.embedding(small,large,Number(id));
  }
  function children(g,p,long,guide){if(hooks.board)hooks.board(g,p,long);const m=g.length,d=g.map(pop),hi=d.reduce((h,v,i)=>h|(v>=4?1<<i:0),0),need=(p<2?2:3)-d[p];assert(p<m&&need>0&&(p<2||(d[0]===2&&d[1]===2)),'unready pivot');function elim(a,t,first=null){function walk(v,seen,left){stats.pruneVisits++;let row=a[v]&~seen;if(first!==null&&v===p)row&=first;if(left===1){t&=~row;return;}while(row&&t){let u=31-Math.clz32(row),z=1<<u;row^=z;walk(u,seen|z,left-1);}}for(let L of long?[3,7,15]:[3,7])if(t) {
      if(L!==15 || first!==null || guide===null) {walk(p,1<<p,L);continue;}
      stats.guidedCalls=(stats.guidedCalls||0)+1;
      for(const initialWord of guide){
        let word=initialWord,seen=1<<p,vertex=p;
        for(let n=0;n<6;n++){
          stats.rankedPrefixSteps=(stats.rankedPrefixSteps||0)+1;
          const labels=[];let row=a[vertex]&~seen;
          while(row){const j=31-Math.clz32(row);row^=1<<j;labels.push(j);}
          if(!labels.length)throw Error('rank leaves physical graph');
          vertex=labels[word%labels.length];
          word=Math.floor(word/labels.length);seen|=1<<vertex;
        }
        if(word!==0)throw Error('noncanonical excess rank');
        walk(vertex,seen,9);
      }
    }return t;}
 let mask=0;for(let x=2;x<m;x++)if(x!==p&&!(g[p]&(1<<x))&&!(d[x]>=3&&(g[x]&(3|hi))))mask|=1<<x;mask=elim(g,mask);let classes=[],by=new Map();for(let x=2;x<m;x++)if(mask&(1<<x)){if(!by.has(g[x])){by.set(g[x],[]);classes.push(by.get(g[x]));}by.get(g[x]).push(x);}if(hooks.classes)hooks.classes(classes,need);const out=[];function add(a,x){let z=a.slice();if(x===z.length)z.push(0);z[p]|=1<<x;z[x]|=1<<p;return z;}function next(k,old,missing){if(k<classes.length){for(let q=0;q<=Math.min(missing,classes[k].length);q++)next(k+1,[...old,...classes[k].slice(0,q)],missing-q);return;}if(m+missing>21)return;let a=g,past=0;for(let x of old){if(past&&!elim(a,1<<x,past))return;a=add(a,x);past|=1<<x;}while(missing-->0)a=add(a,a.length);out.push(a);}next(0,[],need);return out;}
 const proven=[];for(let i=0;i<n;i++){let p=0,s={p:head[i].start},cache=new Map();
 function verify(g,depth){assert(depth<=19,'depth');stats.maximumDepth=Math.max(stats.maximumDepth,depth);stats.nodes++;let local=p++,[tag,guide]=action(s);if(tag===23){let prior=i-Number(readWire(s));assert(proven[prior]&&cat[prior].length===g.length&&g.every((v,j)=>v===cat[prior][j]),'boundary mismatch');stats.boundary++;}else if(tag===24||tag===25){let delta=Number(readWire(s)),rank=readWire(s);if(tag===24){assert(delta>0&&delta<=local&&cache.has(local-delta),'local forward reference');embed(cache.get(local-delta),g,rank);stats.local++;}else{assert(delta>0&&proven[i-delta],'global forward reference');embed(cat[i-delta],g,rank);stats.external++;}}else if(tag===22){assert(g.some(r=>pop(r)>=4&&g.some((u,j)=>pop(u)>=4&&(r&(1<<j)))),'false high closure');stats.high++;}else{assert(tag<53&&(tag%32)<21,'bad literal');stats.ordinary++;for(let child of children(g,tag%32,tag>=32,guide))verify(child,depth+1);}let absolute=head[i].pos+local;if(retained[absolute>>>3]&(1<<(absolute%8)))cache.set(local,g);}
 verify(cat[i],1);assert(p===head[i+1].pos-head[i].pos&&s.p===head[i+1].start,'wrong unit boundary');proven[i]=true;stats.maximumBlock=Math.max(stats.maximumBlock,p);stats.blocks++;}
 return stats;
}

