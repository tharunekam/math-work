"use strict";
const packId="384e4c66e0cc4a2d05ce5bf244863714c8624bcf", runnerId="e1e8db008b6433fc3cb14ec7a330600fa410e503";
function fragment(pack,runner,n,prior={},ms=45000){
 const a={exports:{}};Function("module",runner)(a);
 if(a.exports.gitBlob(runner)!==runnerId)throw Error("runner digest");
 const tag="return open(normalize(x.startsWith(\".\")?dir+x:x));";
 if(runner.split(tag).length!==2)throw Error("loader location");
 const injected=runner.replace(tag,"const id=normalize(x.startsWith(\".\")?dir+x:x),api=open(id); return k===mainFile?intercept(id,api):api;");
 const mainFile="research-notes/asymptotic/cutoff-"+n+".js",collected={...prior},impl=new Map(),end=Date.now()+ms,done=Symbol(),newKeys=[];
 const packer=(k,v)=>typeof v==="bigint"?{$exactBigInteger:v.toString()}:typeof v==="function"?{$function:impl.get(v)||v.toString()}:v;
 const unpacker=(k,v)=>v&&typeof v==="object"&&"$exactBigInteger"in v?BigInt(v.$exactBigInteger):v;
 function intercept(id,api){
  if(!api||typeof api.verify!=="function")return api;
  const ret={...api};const wrapped=(...args)=>{
   const key=id+"@"+a.exports.gitBlob(JSON.stringify(args,packer));
   if(key in collected)return JSON.parse(collected[key],unpacker);
   if(newKeys.length&&Date.now()>=end)throw done;
   const out=api.verify(...args),json=JSON.stringify(out,packer);if(typeof json!=="string")throw Error("non-data output "+id);
   collected[key]=json;newKeys.push(key);return out;
  };
  impl.set(wrapped,id+".verify");ret.verify=wrapped;return ret;
 }
 const m={exports:{}};Function("module","mainFile","intercept",injected)(m,mainFile,intercept);
 try{
  const output=m.exports.run(pack,n);return {order:n,packId,runnerId,complete:true,newKeys,cache:collected,output};
 }catch(e){
  if(e!==done)throw e;return {order:n,packId,runnerId,complete:false,newKeys,cache:collected};
 }
}
module.exports={fragment};
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),[pack,runner,n,prior,out,ms]=process.argv.slice(2);
 if(!out)throw Error("node fragment.cjs sources.json runner.cjs N old.json|- result.json [budgetMs]");
 const before=prior==="-"?{}:JSON.parse(fs.readFileSync(prior,"utf8")).cache;
 const result=fragment(JSON.parse(fs.readFileSync(pack,"utf8")),fs.readFileSync(runner,"utf8"),Number(n),before,Number(ms)||45000);
 fs.writeFileSync(out,JSON.stringify(result)+"\n");console.log(JSON.stringify({order:result.order,complete:result.complete,certified:result.newKeys.length,total:Object.keys(result.cache).length}));
}