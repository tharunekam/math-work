"use strict";
const fs=require("node:fs"),path=require("node:path");
const base=path.resolve(__dirname,"../order49-native-44");
const M=require(path.join(base,"stream.js")).factory(k=>fs.readFileSync(path.join(base,"engine",k),"utf8"),44);
const expected=require("./scalar.json"),actual=M.scalar();
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("scalar discrepancy");
console.log(JSON.stringify({n:actual.n,L:actual.L,cuts:actual.cuts.length}));
