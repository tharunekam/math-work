"use strict";
const fs=require('node:fs'),path=require('node:path'),files={};for(const k of fs.readdirSync(__dirname)){if(k.endsWith('.js')||k.endsWith('.json')||k.endsWith('.gz.b64'))files[k]=fs.readFileSync(path.join(__dirname,k),'utf8');}
const energies=process.argv.slice(2).map(Number);console.log(JSON.stringify(require('./packed-replay').verify(files,energies.length?{energies}:{})));
