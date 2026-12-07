"use strict";
const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),zlib=require("node:zlib");
const {safeOldFlags,flagOrbits,colourOrbits,genericColours,buildMarkedOld15}=require("./engines");
const repo=process.argv[2],sources={173:"b2d1adc82e4a171eed973c1451fce92f295535ef",174:"f5e08c85697be5f82cf867a77c0e66c370926f6a"};
for(const e of [173,174]){
 const raw=cp.execFileSync("git",["-C",repo,"cat-file","blob",sources[e]],{maxBuffer:20*1024*1024});
 const words=(e===173?zlib.gunzipSync(raw):raw).toString("utf8").trim().split(/\s+/);
 const F=safeOldFlags(13,e,179-e,words),by=new Map(),lines=[];
 for(const [j,[i,z,D]]of F.flags.entries()){const g=by.get(i)||[];g.push([j,z,D]);by.set(i,g);}
 let count=0,physical=0,labelled=0;
 for(const [i,group]of by){
  const old=words[i],h=flagOrbits(old,group.map(x=>x.slice(1)),13),edge=new Uint8Array(8192);let bits=0;
  for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++)edge[1<<a|1<<b|1<<c]=old[bits++]==="1"?1:0;
  for(const o of h.orbits){
    const row=group[o.representative][0],[,z,D,k]=F.flags[row],dual=[],blank=[];
    for(let x=0;x<13;x++)if(D>>x&1){dual.push([z,x]);for(let y=x+1;y<13;y++)if((D>>y&1)&&edge[1<<z|1<<x|1<<y])blank.push([x,y]);}
    const colours=[],n=genericColours(13,old,dual,blank,v=>colours.push(v));
    if(n.count===null||+n.count!==colours.length)throw Error("incomplete colour count");
    labelled+=colours.length*o.members.length;
    for(const R of colourOrbits(colours,o.stabilizer,13).representatives){
      const w=buildMarkedOld15(old,z,R.colour),E=new Set(w);
      if(w.length!==269||E.size!==269||w.filter(v=>(v&3)===3).length!==12)throw Error("edge or mark count");
      for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++)for(let d=c+1;d<15;d++){
        physical++;if(E.has(1<<a|1<<b|1<<c)&&E.has(1<<a|1<<b|1<<d)&&E.has(1<<a|1<<c|1<<d)&&E.has(1<<b|1<<c|1<<d))throw Error("tetrahedron");
      }
      count++;lines.push([i,z,D,k,o.members.length,o.stabilizer.order,R.colour].join("\t"));
    }
  }
 }
 const saved=fs.readdirSync(__dirname).filter(x=>x.startsWith("marked-"+e+"-")).sort().map(x=>fs.readFileSync(path.join(__dirname,x),"utf8")).join("");
 if(saved!==lines.join("\n")+"\n")throw Error("canonical roster changed");
 console.log(JSON.stringify({e,count,labelled,physical}));
}
