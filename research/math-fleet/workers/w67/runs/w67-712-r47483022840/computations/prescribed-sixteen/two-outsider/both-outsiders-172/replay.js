"use strict";
const cp=require("node:child_process"),zlib=require("node:zlib"),assert=require("node:assert/strict"),e=require("./engines"),{subflags}=require("./projection");
const p=e.profileList(subflags),expected=require("./receipt.json"),out={profile:{q:p.total,reduced:p.reduced,tight:p.tight,surviving:p.accepted.length},layers:{}};
for(const [size,oid]of [[174,"f5e08c85697be5f82cf867a77c0e66c370926f6a"],[173,"b2d1adc82e4a171eed973c1451fce92f295535ef"]]){
 const raw=cp.execFileSync("git",["-C",process.argv[2],"cat-file","blob",oid],{maxBuffer:16*1024*1024});
 const words=(size===173?zlib.gunzipSync(raw):raw).toString().trim().split(/\s+/);
 const rows=p.accepted.filter(r=>r[1]===size),each=rows.map(r=>({r,old:0,masks:0,potential:0,x:0})),run=e.extensionCounter(),stats=e.priorFlags(words,rows,(i,z,ids,c,w,link)=>{
  for(const j of ids){const p=run(z,c,rows[j],link),rec=each[j];rec.old++;rec.masks+=p[0];rec.potential+=p[1];rec.x+=p[2];}
 });out.layers[size]={rows:each,stats};
}
assert.deepEqual(out,expected);console.log(JSON.stringify(out));
