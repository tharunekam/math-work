"use strict";
const fs=require('node:fs'),path=require('node:path'),runner=require('./packed-replay.js');
const args=process.argv.slice(2),n=Number(args[0]);if(![53,54,55,56,57].includes(n))throw Error('supply one integer order from 53 through 57');
if(args.length>2||(args.length===2&&args[1]!=='--use-verified-inputs'))throw Error('unexpected option');
const read=k=>fs.readFileSync(path.join(__dirname,k),'utf8');
console.log(JSON.stringify(runner.verify(read,n,{fullInputs:args.length===1})));
