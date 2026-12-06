import fs from "node:fs";
import crypto from "node:crypto";
import {execFileSync} from "node:child_process";
import {gunzipSync} from "node:zlib";
import {scopedCover} from "./perfect_squared_pair_families.mjs";
import {fileURLToPath} from "node:url";

export function extendedMasks(encoded, input, start, end, high=false) {
  const unique=[...new Set([...input.geom140,...input.pairedLow])];
  if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||end<start||end>input.newAnchors.length) {
    throw Error("invalid anchor range");
  }
  return scopedCover(encoded,[],{lowBoards:unique,
    fresh:input.newAnchors.slice(start,end).map(mask=>[mask]),
    actual:high?input.high128:[]});
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const [zip,inventory,startText,endText,highText,out]=process.argv.slice(2);
  const input=JSON.parse(fs.readFileSync(inventory,"utf8"));
  const gz=execFileSync("unzip",["-p",zip,"combined.delta.gz"],{maxBuffer:20*1024*1024});
  const data=gunzipSync(gz);
  if(data.length!==6116399 || crypto.createHash("sha256").update(data).digest("hex")!==input.stream_sha256){
    throw Error("wrong raw mask stream");
  }
  const result=extendedMasks(data.toString("base64"),input,Number(startText),Number(endText),highText==="high");
  fs.writeFileSync(out,JSON.stringify(result,null,2)+"\n");
}
