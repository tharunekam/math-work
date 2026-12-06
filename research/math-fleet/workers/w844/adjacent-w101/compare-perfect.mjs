import fs from "node:fs";
import {scanPerfectInventory} from "./scan-perfect.mjs";
import os from "node:os";
import path from "node:path";
import {execFileSync} from "node:child_process";
import {fileURLToPath, pathToFileURL} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const ranges=[1054,1154,1254,1354,1454];
const audits=ranges.map(n=>JSON.parse(fs.readFileSync(path.join(here,`moews-order15-${n}-${n+99}`,"results.json"),"utf8")));
const audit=audits[0];
const temp=fs.mkdtempSync(path.join(os.tmpdir(),"w101-rectangle-audit-"));
try {
  for (const file of Object.values(audit.input_files)) {
    const target=path.join(temp,file);
    fs.mkdirSync(path.dirname(target),{recursive:true});
    fs.writeFileSync(target,execFileSync("git",["show",audit.w101_ref+":"+file]));
  }
  const mod=key=>import(pathToFileURL(path.join(temp,audit.input_files[key])).href);
  const {scanSubinventory}=await mod("scanner");
  const {model,decodeRectangle}=await mod("model");
  const {fourCorners}=await mod("crossings");
  const run=row=>{
    const raw=decodeRectangle(row);
    const original=scanSubinventory(raw.w,raw.h,raw.tiles,audit.labels,audit.cap,{model,fourCorners});
    const filtered=scanPerfectInventory(raw.w,raw.h,raw.tiles,audit.labels,audit.cap,{model,fourCorners});
    if(JSON.stringify(original)!==JSON.stringify(filtered)) throw Error("The exhaustive enumerations differ");
    return filtered;
  };
  const c=run(audit.control.source);
  if(!c.positive.some(([u,v,hex])=>u===149&&v===244&&hex===audit.control.hex))throw Error("Control failed");
  for(const group of audits) for(const row of group.rows) {
    const actual=run(row.order_dimensions_sizes);
    if(JSON.stringify(actual.stats)!==JSON.stringify(row.stats) ||
       JSON.stringify(actual.positive)!==JSON.stringify(row.positives))throw Error("Mismatch on line "+row.line);
  }
  console.log(JSON.stringify({ranges:audits.map(a=>a.source_numbers),rows:audits.reduce((n,a)=>n+a.rows.length,0)}));
} finally {fs.rmSync(temp,{force:true,recursive:true});}
