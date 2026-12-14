import fs from 'node:fs';
function replay(src) {
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 const defs=new Map();
 for(const m of src.matchAll(/^private def ([tw]\d+) \(i : Nat\) : Nat := (.+)$/gm)){
   let ts=m[2].match(/0x[0-9a-f]+|[tw]\d+|if|then|else|i|<|\(|\)|\d+/g), at=0;
   function parse(){let t=ts[at++];if(t==="("){let v=parse();assert(ts[at++]===")","missing )");return v}if(t==="if"){assert(ts[at++]==="i"&&ts[at++]==="<","if");let k=Number(ts[at++]);assert(ts[at++]==="then","then");let a=parse();assert(ts[at++]==="else","else");return [k,a,parse()]}if(/^[tw]/.test(t)){assert(ts[at++]==="i","ref");return t}return BigInt(t)}
   let tree=parse();assert(at===ts.length,"trailing tokens "+m[1]);defs.set(m[1],tree);
 }
 function evalTree(t,i){if(typeof t==="bigint")return t;if(typeof t==="string")return evalTree(defs.get(t),i);return evalTree(i<t[0]?t[1]:t[2],i)}
 const pages=Array.from({length:243},(_,i)=>evalTree("t0",i)),words=Array.from({length:1776},(_,i)=>(evalTree("w0",Math.floor(i/16))>>BigInt(105*(i%16)))&((1n<<105n)-1n));
 let offset=0,pos=0,maxDepth=0,dfsCalls=0,count={},storeCount=0,overwrite=0,mapChecks=0,included=0,edgeChecks=0,maxBranch=0,fastCalls=0,upperChecks=0,upperFullCalls=0,fastCandidateEdges=0;
 function field(off,n){assert(off+n<=pages.length*2048,"past tape at "+pos+" "+off);let j=Math.floor(off/2048),bit=off%2048;return Number(((pages[j]>>BigInt(bit)) | ((pages[j+1]||0n)<<BigInt(2048-bit)))&((1n<<BigInt(n))-1n))}
 function read(){let keep=field(offset,1),slot=keep?field(offset+1,8):null;let tag=offset+1+(keep?8:0),h=field(tag,2),x=tag+2,cmd,u,v,word;
 if(h===0){cmd="reference";u=field(x,8);let j=x+8;if(!field(j,1)){word=field(j+1,1);offset=j+2}else if(!field(j+1,1)){word=2+field(j+2,4);offset=j+6}else{word=field(j+2,11);offset=j+13}}
 else if(h===1){cmd="mark";u=field(x,5);offset=x+5}
 else if(h===2){cmd=field(x,1)?"branch":"short";u=field(x+1,5);offset=x+6}
 else if(!field(x,1)){cmd="edge";u=field(x+1,5);v=field(x+6,5);offset=x+11}
 else if(!field(x+1,1)){cmd="three";offset=x+2}
 else{cmd=field(x+2,1)?"high":"adjacent";u=field(x+3,5);v=field(x+8,5);offset=x+13}
 return {slot,cmd,u,v,word}}
 const N=21,all=Array.from({length:N},(_,i)=>i),bit=i=>1<<i,has=(m,i)=>(m&bit(i))!==0,pc=m=>{let c=0;while(m){m&=m-1;c++}return c};
 const cache=new Map(),trace=[];
 function visit(b,depth){
   const start=offset,id=pos++,{slot,cmd,u,v,word}=read();maxDepth=Math.max(maxDepth,depth);assert(depth<=128,"fuel");count[cmd]=(count[cmd]||0)+1;
   const [rows,marks]=b,deg=rows.map(pc),marked=i=>has(marks,i),adj=(i,j)=>has(rows[i],j),ns=rows.map(r=>all.filter(j=>has(r,j))),mcount=pc(marks);
   const ordinary=i=>mcount>=2&&!marked(i)||ns[i].some(j=>marked(j)||deg[j]>=4),min=i=>ordinary(i)?3:2;
   const blocked=i=>marked(i)&&deg[i]>=2||deg[i]>=3&&ns[i].some(j=>marked(j)||deg[j]>=4);
   function forbidden(u){let mask=0;function dfs(v,used,k){dfsCalls++;if(k===3||k===7||k===15)mask|=bit(v);if(k===15)return;for(let w of ns[v])if(!has(used,w))dfs(w,used|bit(w),k+1)}dfs(u,bit(u),0);return mask}
   function upper(u){
      const before=dfsCalls,no=forbidden(u);upperFullCalls+=dfsCalls-before;
      const original=all.filter(v=>adj(u,v)||u!==v&&!blocked(v)&&!has(no,v));
      let active=0;
      for(let v of all)if(v!==u&&!blocked(v))active|=bit(v);
      fastCandidateEdges+=pc(active);
      function sweep(v,used,depth,left){
        fastCalls++;
        if(depth===0)return left&~bit(v);
        if(depth===1)return left&~(rows[v]&~used);
        if((left&used)===left)return left;
        if(depth===2){let two=0;for(let w of ns[v])if(!has(used,w))two|=rows[w];return left&~(two&~used)}
        for(let w of ns[v])if(!has(used,w)&&left){let marked=used|bit(w);if((rows[w]&marked)!==rows[w])left=sweep(w,marked,depth-1,left)}
        return left;
      }
      for(let d of [3,7,15])active=sweep(u,bit(u),d,active);
      const fast=all.filter(v=>adj(u,v)||has(active,v));
      assert(original.join(",")===fast.join(","),"fast upper row mismatch "+id);upperChecks++;
      return original;
   }
   function add(u,v){let rr=rows.slice();rr[u]|=bit(v);rr[v]|=bit(u);return [rr,marks]}
   const mark=u=>[rows,marks|bit(u)];let children=[];
   if(cmd==="reference"){
     assert(cache.has(u),"missing cache "+id+" slot "+u);let old=cache.get(u),[rr,mm]=old.b;
     if((mm&marks)===mm&&rr.every((r,i)=>(r&rows[i])===r)){included++}else{
       assert(word<words.length,"word table bound");let w=words[word],image=all.map(i=>Number((w>>BigInt(i*5))&31n));
       assert(new Set(image).size===N&&image.every(i=>i<N),"bad image "+id);
       assert(all.every(i=>!has(mm,i)||marked(image[i])),"bad marked image "+id);
       for(let i of all)for(let j of all)if(has(rr[i],j)){edgeChecks++;assert(adj(image[i],image[j]),"bad edge image "+id)}mapChecks++;
     }
   }else{
     if(u!==undefined)assert(u<N,"vertex "+id);if(v!==undefined)assert(v<N,"vertex "+id);
     if(cmd==="branch"){assert(!marked(u)&&deg[u]<3,"ineligible branch "+id);let no=forbidden(u);
       if(deg[u]===2&&mcount<2&&ns[u].every(j=>!marked(j)&&deg[j]<4))children.push(mark(u));
       for(let j of all)if(j!==u&&!adj(u,j)&&!blocked(j)&&!has(no,j))children.push(add(u,j));
     }else if(cmd==="mark"){assert(upper(u).length<=2,"invalid mark "+id);children=[mark(u)]}
     else if(cmd==="edge"){let a=upper(u);assert(a.length<=min(u)&&a.includes(v),"invalid edge "+id);children=[add(u,v)]}
     else if(cmd==="short")assert(upper(u).length<min(u),"invalid short "+id)
     else if(cmd==="three")assert(mcount>2,"invalid three "+id)
     else if(cmd==="adjacent")assert(marked(u)&&marked(v)&&adj(u,v),"invalid adjacent "+id)
     else if(cmd==="high")assert(marked(u)&&adj(u,v)&&deg[v]>=4,"invalid high "+id)
     else throw Error("unknown command");
   }
   maxBranch=Math.max(maxBranch,children.length);
   const rec={id,start,after:offset,depth,cmd,slot,childCount:children.length,ref:cmd==="reference"?cache.get(u).id:null};trace.push(rec);
   for(let child of children)visit(child,depth+1);
   if(slot!==null){if(cache.has(slot))overwrite++;cache.set(slot,{b,id});storeCount++}
   rec.end=pos;rec.endOffset=offset;
 }
 visit([all.map(i=>(i>0?bit(i-1):0)|(i<N-1?bit(i+1):0)),0],1);
 let trailingNonzero=0;for(let i=offset;i<pages.length*2048;i++)if(field(i,1))trailingNonzero++;
 assert(trailingNonzero===0,"nonzero trailing tape "+trailingNonzero);
 const threshold=160,blocks=[];function partition(i){let rec=trace[i];if(rec.end-i<=threshold){blocks.push({start:i,end:rec.end,bits:[rec.start,rec.endOffset],kind:"subtree"});return rec.end}blocks.push({start:i,end:i+1,bits:[rec.start,rec.after],kind:"parent"});let j=i+1;while(j<rec.end)j=partition(j);return rec.end}partition(0);
 assert(blocks.every((b,i)=>b.start===(i?blocks[i-1].end:0))&&blocks.at(-1).end===pos,"partition");
 return {events:pos,offset,counts:count,depth:maxDepth,dfsCalls,storeCount,overwrite,finalSlots:cache.size,included,mapChecks,edgeChecks,maxBranch,blocks:blocks.length,subtreeBlocks:blocks.filter(b=>b.kind==="subtree").length,maxBlock:Math.max(...blocks.map(b=>b.end-b.start)),trailingNonzero,upperChecks,upperFullCalls,fastCalls,fastCandidateEdges,plan:blocks};
}
console.log(JSON.stringify(replay(fs.readFileSync(process.argv[2], 'utf8')),null,2));
