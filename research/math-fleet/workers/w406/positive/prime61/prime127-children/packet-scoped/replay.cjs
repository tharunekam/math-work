"use strict";
const fs = require("node:fs"), path=require("node:path"), crypto=require("node:crypto");
const [numeric, templateName, mathRoot, planPath, output, boundRaw="48"]=process.argv.slice(2);
const n=path.resolve(numeric), bound=Number(boundRaw);
const {DegreeReader}=require(path.join(n,'47-degree-replay.cjs'));
const {check}=require(path.join(n,'high47.cjs'));
const template=fs.readFileSync(templateName,'utf8');
const hash = s=>crypto.createHash('sha1').update('blob '+Buffer.byteLength(s)+'\0').update(s).digest('hex');
const original=fs.readFileSync(path.join(n,"47-degree-v2.lean"),'utf8');
if(hash(original)!=="55cc2f51e4ea2e0e7de456c96ecf1d8aac56a8b6")throw Error("packet mismatch");
const meta=JSON.parse(fs.readFileSync(path.join(n,"47-degree-v2-cursors.json")));
const reader=new DegreeReader(original,meta);
const arithmetic=require(path.resolve(mathRoot,"zero/direct/verify_847.cjs")).arithmetic(template);
const cursorRows=Object.values(meta).find(v=>Array.isArray(v)&&v.length>400);
const record=cursorRows.find(row=>row[0]===475);
if(!record)throw Error("Missing immutable original root cursor");
[reader.bit,reader.byte,reader.index,reader.next]=record[1];
const start={level:41,b:257,c:0,D:"1099511627776",X:[13,47,61,127,151,257]};
const arm={state:start,prior:752};
let hit=false, skipCount=0, size=0,priced=0,edges=0,terminal=0;const groups=[];
const setKey=xs=>xs.map(String).sort().join(',');
function find(st,prior){if(hit)return;
 if(JSON.stringify(st)===JSON.stringify(start)){
  hit=true;groups.push(visit(st,prior,st.X.map(BigInt)));return;
 }
 if(++skipCount>100)throw Error("Target not reached in the first 100 source states");
 const w=reader.step(st,prior);
 if(!check(st,w))throw Error("Preceding row failed");
 for(const ch of w.children){find(ch,w.z);if(hit)return;}
}
function visit(st,prior,xs){
 const order=size++;const before=reader.position(),w=reader.step(st,prior),ds=BigInt(st.D);
 if(!check(st,w))throw Error("Historical pricing failed at "+order);
 let children=[];
 if(w.terminal){terminal++;if(6n*xs.reduce((a,b)=>a*b,1n)>ds)throw Error("False terminal");}
 else{priced++;const p=st.X.map((x,i)=>[String(x),BigInt(w.costs[i])]);const costs=xs.map(x=>new Map(p).get(String(x)));
  const bad=arithmetic.price(BigInt(st.b),ds,xs,BigInt(w.z),BigInt(w.H),BigInt(w.scale),costs);
  if(bad)throw Error("Actual source pricing failed at "+order+": "+bad);
  const expected=arithmetic.successor(BigInt(st.b),ds,xs,BigInt(w.z)).sort((a,b)=>a[0]<b[0]?-1:1);
  if(w.children.length!==expected.length)throw Error("Actual source child count");
  for(let k=0;k<expected.length;k++){const [q,d,x]=expected[k], ch=w.children[k];
   if(String(q)!==String(ch.b)||String(d)!==ch.D||setKey(x)!==setKey(ch.X)||ch.level!==st.level-1||ch.c!==0)throw Error("Actual source child identity");
   children.push(visit(ch,w.z,x));edges++;}
 }
 let count=1+children.reduce((a,c)=>a+c.count,0);
 while(count>bound){let best=children.reduce((b,c,i)=>c.count>children[b].count?i:b,0),cut=children[best];if(!cut.count)throw Error("invalid partition");count-=cut.count;
  let id=groups.length;groups.push(cut);children[best]={count:0,deps:[id]};}
 return {level:st.level,b:st.b,D:st.D,X:xs.map(String),prior,before,after:reader.position(),preorder:order,count,deps:children.flatMap(c=>c.deps)};
}
find(arm.state,arm.prior);
if(!hit||size!==8366||edges!==size-1||groups.reduce((a,g)=>a+g.count,0)!==size||groups.at(-1).before.join()!==record[1].join()||groups.at(-1).after.join()!==record[2].join())throw Error("Incomplete source replay "+JSON.stringify({hit,size,priced,edges,groups:groups.length,last:groups.at(-1),record}));
fs.writeFileSync(output,JSON.stringify({source:hash(template),original_packet:hash(original),start,bound,size,priced,edges,terminal,skipCount,metrics:arithmetic.metrics,groups})+"\n");
console.log(JSON.stringify({size,priced,edges,terminal,skipCount,groups:groups.length,metrics:arithmetic.metrics}));
