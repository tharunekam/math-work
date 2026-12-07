"use strict";
const fs=require("node:fs"),src=fs.readFileSync("./cell-core51.js","utf8").replaceAll("'past-assignment'","'edge-assignment'").replaceAll("'past-assignment65'","'edge-assignment65'"),m={exports:{}};
new Function("module",src)(m);const a=m.exports.local51(require("./edge-v8.json"),require("./gram-full.json"),54,"dense");
fs.writeFileSync("saved/edge-54.json",JSON.stringify(a));
