"use strict";
const fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib"),{Reader}=require("./47-replay.cjs");
const start={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]};
function index(reader,output,limit=1000) {
  let all=0,positive=0,positiveNonterminal=0,zeroRoots=0,chunks=0,nextChunk=0,maxLocal=0;
  function saveChunk(desc) {
    const id=nextChunk++;maxLocal=Math.max(maxLocal,desc.local);
    output("chunks",{id,...desc.root,own_rows:desc.local,child_chunks:desc.deps});++chunks;return id;
  }
  function visit(state,parentC,parentZ) {
    const first=all++,begin=reader.position(),witness=reader.step(state,parentZ);
    const self=reader.position();let parents=[],local=1,dep=[];
    for(const child of witness.children) {
      const part=visit(child,state.c,witness.z);
      if(state.c===0) {parents.push(part);local+=part.local;}
    }
    const end=reader.position(),root={state,parentZ,preorder:first,rows:all-first,begin,end};
    if(state.c>0){
      ++positive;if(!witness.terminal)++positiveNonterminal;
      output("positive",{...root,after_self:self,witness});return null;
    }
    const picked=new Set();
    if(local>limit){
      const largest=parents.map((p,i)=>[p.local,i]).sort((a,b)=>b[0]-a[0]);
      for(const [cost,i] of largest){
        if(local<=limit)break;
        if(cost>1){picked.add(i);local-=cost-1;}
      }
    }
    if(local>limit)throw Error("A direct fanout exceeds the chunk limit");
    parents.forEach((p,i)=>{if(picked.has(i))dep.push(saveChunk(p));else dep.push(...p.deps);});
    const desc={root,local,deps:dep};
    if(parentC>0){
      const id=saveChunk(desc);++zeroRoots;
      output("zero-roots",{...root,chunk:id});return null;
    }
    return desc;
  }
  visit(start,null,null);
  return {all,positive,positive_nonterminal:positiveNonterminal,zero_roots:zeroRoots,zero_chunks:chunks,maximum_local_nodes:maxLocal,limit,final_position:reader.position()};
}
module.exports={index};
if(require.main===module){
  const [packetFile,directory,limit]=process.argv.slice(2),packet=JSON.parse(fs.readFileSync(packetFile,"utf8"));
  fs.mkdirSync(directory,{recursive:true});const handles={};
  for(const kind of ["positive","zero-roots","chunks"])handles[kind]=fs.openSync(path.join(directory,kind+".jsonl"),"w");
  const result=index(new Reader(packet),(kind,v)=>fs.writeSync(handles[kind],JSON.stringify(v)+"\n"),Number(limit||1000));
  for(const [kind,fd] of Object.entries(handles)){
    fs.closeSync(fd);const filename=path.join(directory,kind+".jsonl");
    fs.writeFileSync(filename+".gz",zlib.gzipSync(fs.readFileSync(filename),{level:9,mtime:0}));
  }
  fs.writeFileSync(path.join(directory,"summary.json"),JSON.stringify(result)+"\n");
  console.log(JSON.stringify(result));
}
