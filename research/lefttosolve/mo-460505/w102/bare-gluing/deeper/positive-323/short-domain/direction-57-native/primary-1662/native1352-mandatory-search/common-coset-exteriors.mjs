import { loadEnvironment } from './screen-required-1352.mjs';
import {projectCosetFlags,verifyCosetFlag} from './coset-membership-1352.mjs';
import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const [previous,out]=process.argv.slice(2),roster=JSON.parse(readFileSync(previous,'utf8')).first_possible_rows,G=loadEnvironment();
if(roster.length!==141||new Set(roster).size!==141)throw Error('wrong original finite domain');
let common=null,total=0;for(const id of roster){
 const host=G.bank.get('19:'+id),expanded=projectCosetFlags(G,host);if(expanded.impossible)throw Error('earlier model now rejected');
 for(const e of expanded.proof.values())verifyCosetFlag(G,host,e);
 const colors=new Set(expanded.proof.keys());if(common===null)common=colors;else for(const index of common)if(!colors.has(index))common.delete(index);
 total+=colors.size;
}
const cells=Array.from(common).sort((a,b)=>a-b),raw=Buffer.alloc(4*cells.length);cells.forEach((v,i)=>raw.writeUInt32LE(v,4*i));
const proofs=cells.map(i=>({index:i,fragment:Math.floor(i/G.N),point:i%G.N,alternatives:[]}));const choices=[];
for(const id of roster){const table=G.bank.get('19:'+id),e=projectCosetFlags(G,table);for(const p of proofs){const witness=e.proof.get(p.index);verifyCosetFlag(G,table,witness);p.alternatives.push(witness.slice(1,4));}choices.push(id);}
writeFileSync(out,JSON.stringify({condition:'7:1352',complete_conditional_native19:choices,previous:'0759fc7eaf7896e85a53a30f3ef981a278482118',total_private_exteriors:total,common_new_exteriors:cells.length,sha256:createHash('sha256').update(raw).digest('hex'),proofs})+'\n');
console.log(JSON.stringify({private:total,common:cells.length}));

