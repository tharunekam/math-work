"use strict";
const fs=require("node:fs"),path=require("node:path"),{auditExtension}=require("./verify-cyclotomic-degree.js"),{auditOrders,mobiusLucas}=require("./verify-1119-partial-orders.js"),{meetInMiddle,auditPrefix}=require("./cyclotomic-crt.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8")),b=read("1119-partial-orders.json"),N=BigInt(b.cofactor);auditOrders(N,b.orders);
if(mobiusLucas(b.support)!==BigInt(b.known_factor)*N)throw Error("primitive quotient");
for(const name of process.argv.slice(2)){const receipt=read(name),ext=receipt.degrees.map(d=>read("1119-cyclotomic-degree-"+d+".json"));
 for(const row of ext)auditExtension(N,row);
 const active=receipt.census.moduli.slice(1).map(Number);
 const x=meetInMiddle(N,b.orders,ext,receipt.census.representatives_checked,active),y=auditPrefix(N,b.orders,ext,x);
 if(JSON.stringify(x)!==JSON.stringify(receipt.census)||JSON.stringify(y)!==JSON.stringify(receipt.audit))throw Error("dual census "+name);
 console.log(name,"primitive factor cap",x.primitive_cap,"exact representatives",y.checked);
}
