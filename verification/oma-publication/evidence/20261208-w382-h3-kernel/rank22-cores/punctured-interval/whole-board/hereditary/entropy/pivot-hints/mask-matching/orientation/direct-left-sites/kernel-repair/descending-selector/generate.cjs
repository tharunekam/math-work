"use strict";
const fs=require("node:fs"),path=require("node:path");
const original=fs.readFileSync(process.argv[2],"utf8"),core=fs.readFileSync(path.join(__dirname,"Descending.leanfrag"),"utf8");
const start=original.indexOf("namespace Erdos142Interval90.TruthColumns"),end=original.indexOf("end OMA.Erdos142P23Suffix",start);
if(start<0||end<0)throw Error("missing original enumeration package");
fs.writeFileSync(process.argv[3],original.slice(0,start)+core+"\n"+original.slice(end));
