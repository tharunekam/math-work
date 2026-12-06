/** Reproduce and check the independent row lemmas for the compact shell certificate. */
import {createHash} from "node:crypto";
import {readFileSync, writeFileSync} from "node:fs";
import {join} from "node:path";

function separateSegments(source,maximumRows) {
  const first=source.indexOf("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem page0 : Segment");
  const end=source.indexOf("private theorem allRows (i : Fin ",first);
  if(first<0||end<0)throw Error("missing explicit original row partition");
  const original=source.slice(first,end);
  const pattern=/set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem (page\d+) : Segment (\d+) (\d+) :=\n  by (?:apply eightPages <;> apply eightBlocks <;> |apply eightBlocks <;> )?decide \+kernel\n\n/g;
  const matches=Array.from(original.matchAll(pattern));
  if(!matches.length||matches.map(m=>m[0]).join("")!==original)throw Error("unknown previous proof step");
  const total=Number(source.slice(end).match(/^private theorem allRows \(i : Fin (\d+)\)/)[1]);
  let checked=0;
  const output=[], intervals=[];
  function combine(names) {
    if(names.length===1)return names[0];
    const cut=Math.floor(names.length/2);
    return "(append "+combine(names.slice(0,cut))+" "+combine(names.slice(cut))+")";
  }
  for(const match of matches){
    const name=match[1],first=Number(match[2]),length=Number(match[3]);
    if(first!==checked||length<1)throw Error("gap in old row partition");
    const parts=[];
    for(let relative=0;relative<length;relative+=maximumRows){
      const start=first+relative,count=Math.min(maximumRows,length-relative),part="rowsFrom"+start;
      intervals.push([start,count]);parts.push(part);
      output.push("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem "+part+
                  " : Segment "+start+" "+count+" := by decide +kernel\n\n");
    }
    output.push("private theorem "+name+" : Segment "+first+" "+length+" :=\n  "+combine(parts)+"\n\n");
    checked+=length;
  }
  if(checked!==total||intervals.reduce((sum,p)=>sum+p[1],0)!==total)throw Error("row count changed");
  return {source:source.slice(0,first)+output.join("")+source.slice(end),intervals};
}

const [worker, directory, manifest] = process.argv.slice(2);
if (!worker || !directory) throw Error("usage: node segment_shell_rows.mjs WORKER OUTPUT");
const expected = JSON.parse(readFileSync(manifest || join(worker, "checker/distance-five-segments.json"), "utf8"));
const file = join(directory, expected.path);
const input = readFileSync(file, "utf8");
const sha = text => createHash("sha256").update(text, "utf8").digest("hex");
if (sha(input) !== expected.word_source_sha256) throw Error("incorrect verified word bank");
const proof = separateSegments(input, expected.maximum_rows_per_theorem);
if (sha(proof.source) !== expected.source_sha256 || Buffer.byteLength(proof.source, "utf8") !== expected.bytes ||
    JSON.stringify(proof.intervals) !== JSON.stringify(expected.segments)) {
  throw Error("regenerated row proofs differ from their independent manifest");
}
writeFileSync(file, proof.source, "utf8");
console.log("W402_INDEPENDENT_SEGMENTS", expected.total_rows, proof.intervals.length, expected.source_sha256);
