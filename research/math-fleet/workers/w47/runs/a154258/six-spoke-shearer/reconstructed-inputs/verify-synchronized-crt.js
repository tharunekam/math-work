"use strict";
const {independentJointCensus}=require("./audit-joint-crt.js");
const fs=require("node:fs"),path=require("node:path"),{auditOrders}=require("./verify-1119-partial-orders.js"),{auditDiagonal}=require("./verify-diagonal-witnesses.js"),{jointResidueCensus}=require("./joint-cyclotomic-census.js");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),b=read("1119-partial-orders.json"),n=BigInt(b.cofactor);auditOrders(n,b.orders);
for(const f of process.argv.slice(2)){const item=read(f),rows=item.degrees.map(d=>read("1119-synchronized-degree-"+d+".json"));for(const z of rows)auditDiagonal(n,z.ext,z.joint);const ds=rows.map(z=>z.joint),c=jointResidueCensus(n,b.orders,ds);if(JSON.stringify(c)!==JSON.stringify(item.census)||JSON.stringify(independentJointCensus(n,b.orders,ds,c))!==JSON.stringify(item.audit))throw Error("synchronized census mismatch");console.log(f,c.classes,c.primitive_cap);}
