import fs from "node:fs";
import {createHash} from "node:crypto";
import {verify} from "./determinants.mjs";
const read=file=>fs.readFileSync(new URL(file,import.meta.url),"utf8");
const sha=text=>createHash("sha256").update(text).digest("hex");
const words=JSON.parse(read("fourth-sites.json")),receipt=JSON.parse(read("receipt.json"));
if(sha(read("fourth-sites.json"))!==receipt.word_table_sha256||sha(read("determinants.mjs"))!==receipt.verifier_sha256)throw Error("source digest mismatch");
let cases=0,comparisons=0;
for(const {m,primes,hex} of words.arities){
 const L=m+(m>>1),groups=new Map;
 if(hex.length!==2*L*L)throw Error("wrong family size");
 for(let n=0;n<L*L;n++){
   const v=parseInt(hex.slice(2*n,2*n+2),16),p=primes[v>>7],site=(v&15)-4,degree=(v>>4)&7;
   if(!p||site>=2*m||degree>4)throw Error("invalid site");
   if(!groups.has(p))groups.set(p,[]);
   groups.get(p).push([m,Math.floor(n/L),n%L,p,site,degree]);
   if(m>=7&&site>=m)throw Error("second polygon erroneously used in the one-polygon conclusion");
 }
 for(const [p,rows] of groups){
   const evidence=receipt.groups.find(x=>x.m===m&&x.prime===p),{reports,u}=verify(m,rows,p);
   const count=reports.reduce((v,r)=>v+(r.determinants?.length??0),0);
   if(!evidence||sha(JSON.stringify(reports))!==evidence.reports_sha256||evidence.rows!==reports.length||u!==evidence.character||count!==evidence.nonzero_determinants)throw Error("resultant transcript mismatch");
   comparisons+=count;cases+=reports.length;
   console.log("order",m,"prime",p,"rows",reports.length,"nonzero determinants",count);
 }
}
if(cases!==6451||comparisons!==194936)throw Error("incomplete coverage");
