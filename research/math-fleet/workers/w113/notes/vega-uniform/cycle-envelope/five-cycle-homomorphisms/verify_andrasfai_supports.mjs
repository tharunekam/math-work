import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
function verifyAndrasfai(rows,C){
 const V=rows.map((_,i)=>i),subset=(s,m)=>(s&m)===s,bit=(s,i)=>(s>>i)&1;
 const valid=(x,y)=>[3,4,5].includes((x-y+8)%8), pop=x=>x?1+pop(x&(x-1)):0;
 for(const x of C.maximal){
  if(x.labels.length!==13||V.some(i=>bit(x.support,i)?!Number.isInteger(x.labels[i])||x.labels[i]<0||x.labels[i]>=8:x.labels[i]!==-1))throw Error('Wrong F3 label');
  for(const i of V)for(const j of V)if(bit(x.support,i)&&bit(x.support,j)&&bit(rows[i],j)&&!valid(x.labels[i],x.labels[j]))throw Error('False F3 edge');
 }
 const counts=[];
 for(const s of C.minimal){
  const local=V.filter(i=>bit(s,i));
  if(local.length!==9)throw Error('Wrong obstruction size');
  let proper=0,checked=0;
  for(let code=0;code<3**8;code++){
   const c=[0];let w=code;
   for(let k=1;k<9;k++){c.push(w%3);w=Math.floor(w/3);}checked++;
   if(local.some((v,i)=>local.some((u,j)=>bit(rows[v],u)&&c[i]===c[j])))continue;
   proper++;
   const out=local.map((v,i)=>local.map((u,j)=>bit(rows[v],u)&&(c[i]+1)%3===c[j]));
   // Independent depth-first directed-cycle test (the discovery uses source deletion).
   const status=Array(9).fill(0);
   function visit(i){
    status[i]=1;
    for(let j=0;j<9;j++)if(out[i][j]&&(status[j]===1||(status[j]===0&&visit(j))))return true;
    status[i]=2;return false;
   }
   if(!local.some((_,i)=>!status[i]&&visit(i)))throw Error('Acyclic proper circular coloring '+s);
  }
  counts.push({support:s,normalized3Colorings:checked,properAllCyclic:proper});
 }
 const yes=[],no=[];
 for(let s=0;s<8192;s++){
  const a=C.maximal.some(x=>subset(s,x.support)),b=C.minimal.some(x=>subset(x,s));
  if(a===b)throw Error('Unresolved support '+s);
  (a?yes:no).push(s);
 }
 const Y=new Set(yes),N=new Set(no);
 const maximal=yes.filter(m=>V.every(i=>bit(m,i)||!Y.has(m|1<<i)));
 const minimal=no.filter(m=>V.every(i=>!bit(m,i)||!N.has(m^(1<<i))));
 if(maximal.length!==27||minimal.length!==19||yes.length!==8072||no.length!==120||
    !maximal.every(m=>C.maximal.some(x=>x.support===m))||!minimal.every(m=>C.minimal.includes(m)))throw Error('Bad extremal registry');
 return {positive:yes.length,negative:no.length,positiveMaximal:maximal.length,negativeMinimal:minimal.length,negativeWitnesses:counts};
}
const raw=readFileSync(process.argv[2],"utf8"),cert=JSON.parse(readFileSync(process.argv[3],"utf8"));
if(createHash("sha256").update(raw).digest("hex")!==cert.graph_guard_sha256)throw Error("Wrong graph");
const block=raw.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
const rows=[...block.matchAll(/\| \d+ => (\d+)/g)].map(m=>+m[1]);
const result=verifyAndrasfai(rows,cert);
if(JSON.stringify(result.negativeWitnesses)!==JSON.stringify(cert.negativeWitnesses))throw Error("Obstruction census mismatch");
console.log(JSON.stringify(result));
