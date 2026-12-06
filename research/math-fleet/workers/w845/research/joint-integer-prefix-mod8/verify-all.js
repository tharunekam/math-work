"use strict";
const fs=require("fs"),path=require("path");
function read(n){return JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));}
const seed=read("true-136-seed.json"),bridge=read("mod-eight-through-20400.json"),cert=read("period-certificate.json");
if(bridge.N<cert.seed_through)throw Error("bridge stops before period induction");
console.log(JSON.stringify({bridge:require("./verify-bridge.js").verify(bridge,seed),infinite:require("./verify-period.js").verify(seed,cert)},null,2));
