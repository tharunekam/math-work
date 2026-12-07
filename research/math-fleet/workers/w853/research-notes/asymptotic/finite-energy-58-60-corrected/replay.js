"use strict";
const fs=require('node:fs'),path=require('node:path'),packed={};for(const k of fs.readdirSync(__dirname)){if(k.endsWith('.gz.b64')||k.endsWith('.json')||k.endsWith('.js'))packed[k]=fs.readFileSync(path.join(__dirname,k),'utf8');}
console.log(JSON.stringify(require('./packed-replay').verify(packed,process.argv[2]===undefined?undefined:Number(process.argv[2]))));
