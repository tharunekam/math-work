"use strict";
const fs=require("node:fs"),path=require("node:path");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const {auditDiagonal}=require("./verify-diagonal-witnesses.js");
const {auditNormal}=require("./normal-gaussian-certificates.js");
const {jointResidueCensus}=require("./joint-cyclotomic-census.js");
const {auditStreaming}=require("./audit-streaming-crt.js");
const receipt=read("1119-cap-four-joint-period-census.json");
const base=read("1119-partial-orders.json"),n=BigInt(base.cofactor),rows=[];
for(const degree of receipt.base_degrees){
 const {ext,joint}=read("1119-synchronized-degree-"+degree+".json");
 auditDiagonal(n,ext,joint);
 rows.push(joint);
}
for(const degree of receipt.normal_degrees){
 const {certificate,audit}=read("1119-normal-degree-"+degree+".json");
 if(JSON.stringify(auditNormal(n,certificate))!==JSON.stringify(audit))throw Error("normal audit mismatch");
 rows.push(certificate);
}
const census=jointResidueCensus(n,base.orders,rows),audit=auditStreaming(n,base.orders,rows,census);
if(JSON.stringify(census)!==JSON.stringify(receipt.census)||JSON.stringify(audit)!==JSON.stringify(receipt.audit))throw Error("CRT mismatch");
if(census.primitive_cap!==4||audit.primitive_cap!==4||census.modulus.length!==284||census.classes!=="257040")throw Error("factor ceiling");
console.log("27 joint period certificates, 257040 residue classes, 284-digit modulus, primitive factor ceiling four");
