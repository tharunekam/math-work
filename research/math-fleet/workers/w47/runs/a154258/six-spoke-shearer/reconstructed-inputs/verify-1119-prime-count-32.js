"use strict";
const fs=require("node:fs"),path=require("node:path"),{screenOrderClasses,auditOrders}=require("./verify-1119-partial-orders.js");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const rec=read("1119-prime-count-32.json"),base=read(rec.source),N=BigInt(base.cofactor);auditOrders(N,base.orders);
let cursor=0;for(const f of rec.files){const z=read(f);if(z.lo!==cursor||z.hi<=z.lo)throw Error("gap");const fresh=screenOrderClasses(N,base.orders,z.lo,z.hi);if(JSON.stringify(fresh)!==JSON.stringify(z)||fresh.data.some(r=>r.hits.length||r.gcd!=="1"))throw Error("interval");cursor=z.hi;}
const T=BigInt(base.orders.modulus)*BigInt(cursor)+BigInt(base.orders.residues[1]);if(cursor!==rec.end_exclusive||String(T)!==rec.threshold||T**31n>N||T**32n<=N||rec.full_primitive_cap!==32)throw Error("cutoff");console.log(rec);
