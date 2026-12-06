"use strict";

const {fullShard}=require("./deep-jensen-shard");
function pack(parts) {const n=parts[0].n, refs=[],rk=new Map(),leaves=[];for(const x of parts){if(x.n!==n)throw Error("wrong order");for(const c of x.certificates){if(c.ref){const key=c.ref.join(",");if(!rk.has(key)){rk.set(key,refs.length);refs.push(c.ref);}leaves.push({placed:c.placed,r:rk.get(key)});}else leaves.push({placed:c.placed,exact:c.exact});}}
 return {schema:1,n,identity:parts[0].identity,references:refs,leaves};}
function certify(n){const {makeBank}=n===21?require("./band-tangent-reflected"):require("./band-tangent-proposals");const bank=makeBank(n),parts=[];for(let first=1;first<n;first++){parts.push(fullShard(n,first,{bank,trace:true}));}return pack(parts);}
module.exports={pack,certify};
if(require.main===module){const fs=require("fs"),n=Number(process.argv[2]);if(!Number.isInteger(n)||n<4||n>21||!process.argv[3])throw Error("usage: node certify-deep-band-order.js N output.json, 4<=N<=21");fs.writeFileSync(process.argv[3],JSON.stringify(certify(n))+"\n");}
