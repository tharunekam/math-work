"use strict";
const fs=require("node:fs"),path=require("node:path");
const [numeric,packet,cursors,originals,out]=process.argv.slice(2);
const {DegreeReader}=require(path.join(path.resolve(numeric),"47-degree-replay.cjs"));
const read=new DegreeReader(fs.readFileSync(packet,"utf8"),JSON.parse(fs.readFileSync(cursors,"utf8")));
const old=new Set(JSON.parse(fs.readFileSync(originals,"utf8")).selected.map(r=>r[0]));
const tags=[];for(let i=0;i<278368;i++)tags.push(read.symbol());read.bit=0;
const stack=[[{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},null]],rows=[];
while(stack.length){const [st,parent]=stack.pop(),i=read.index,record=read.step(st,parent);const n=record.children.length;
  if(!record.terminal&&!old.has(i)&&n){if(n>12)throw Error("Unpredicted cutoff rank");rows.push([i,tags[i],n,n*(1+st.X.length)**2]);}
  for(let j=n-1;j>=0;j--)stack.push([record.children[j],record.z]);}
if(read.position().join()!=="727682,46351,278368,-1"||rows.length!==172867)throw Error("Incomplete original forest");
fs.writeFileSync(out,JSON.stringify(rows)+"\n");
