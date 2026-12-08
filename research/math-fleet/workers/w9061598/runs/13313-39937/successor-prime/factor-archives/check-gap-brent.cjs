"use strict";
const fs=require("node:fs"),crypto=require("node:crypto"),assert=require("node:assert/strict");
const buffer=fs.readFileSync(process.argv[2]),oid=crypto.createHash("sha1").update("blob "+buffer.length+"\0").update(buffer).digest("hex");
const expected=require("./gap-brent-base2.json");assert.equal(oid,expected.fileSHA);
const raw=buffer.toString("utf8"),candidates=[...new Set(raw.match(/\d+/g).filter(z=>z.length>=7))],N=2n**3328n+1n,C=N/((2n**256n+1n)*13313n*39937n),A=(13313n**64n+1n)/2n,B=(39937n**64n+1n)/2n,hits={A:[],B:[],C:[],N:[]};
for(const x of candidates)for(const [k,v] of Object.entries({A,B,C,N}))if(v%BigInt(x)===0n)hits[k].push(x);
assert.deepEqual({fileSHA:oid,decimalCandidates:candidates.length,hits},expected);console.log(candidates.length,hits);
