"use strict";
const fs=require("node:fs"),path=require("node:path"),{auditOrders}=require("./verify-1119-partial-orders.js"),{auditDiagonal}=require("./verify-diagonal-witnesses.js"),{jointResidueCensus}=require("./joint-cyclotomic-census.js");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),b=read("1119-partial-orders.json"),n=BigInt(b.cofactor),ds=read("1119-five-diagonal-witnesses.json");auditOrders(n,b.orders);
for(const z of ds)auditDiagonal(n,read("1119-cyclotomic-degree-"+z.degree+".json"),z);
const answer=jointResidueCensus(n,b.orders,ds);if(JSON.stringify(answer)!==JSON.stringify(read("1119-joint-complete-26880.json")))throw Error("joint class replay");console.log(answer.classes,answer.checked,answer.primitive_cap);
