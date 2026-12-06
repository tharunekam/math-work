import fs from "node:fs";
import {scanPerfectInventory} from "./scan-perfect.mjs";
import os from "node:os";
import path from "node:path";
import {execFileSync} from "node:child_process";
import {fileURLToPath, pathToFileURL} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const audit=JSON.parse(fs.readFileSync(path.join(here,"moews-order15-1054-1153","results.json"),"utf8"));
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
  for(const row of audit.rows) {
    const actual=run(row.order_dimensions_sizes);
    if(JSON.stringify(actual.stats)!==JSON.stringify(row.stats) ||
       JSON.stringify(actual.positive)!==JSON.stringify(row.positives))throw Error("Mismatch on line "+row.line);
  }
  console.log(JSON.stringify({range:audit.source_numbers,rows:audit.rows.length,totals:audit.totals}));
} finally {fs.rmSync(temp,{force:true,recursive:true});}
