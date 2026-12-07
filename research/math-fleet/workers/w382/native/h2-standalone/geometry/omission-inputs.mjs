import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const local = path => new URL(path, import.meta.url);

function checkedBytes(path, hash) {
  const data = readFileSync(local(path));
  if (createHash("sha256").update(data).digest("hex") !== hash) throw Error("Input hash mismatch for " + path);
  return data;
}

export function integers(bytes) {
  const result = [];
  for (let i=0; i<bytes.length;) {
    let value=0, shift=0;
    for (;;) {
      if (i===bytes.length || shift>28) throw Error("Malformed ULEB128 stream");
      const byte=bytes[i++];
      value+=(byte&127)*2**shift;
      if (byte<128) {
        if (byte===0 && shift>0) throw Error("Non-canonical ULEB128");
        break;
      }
      shift+=7;
    }
    result.push(value);
  }
  return result;
}

export function canonicalInputs() {
  const words=[], diagram=[];
  const bytes=checkedBytes("../../../census/population22.u64le", "cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0");
  for (let i=0; i<bytes.length; i+=8) words.push(Number(bytes.readBigUInt64LE(i)));
  const meta=JSON.parse(readFileSync(local("./right19-world.json"),"utf8"));
  const pairs=integers(checkedBytes("./right19.bdd","cd7ea757dfc4ac6ff6683ae833b7ba8c8d20d190cf6e092c3fd31ab9f20af0e9"));
  for (const [site,n] of meta.bdd_layers.entries()) {
    for (let i=0; i<n; i++) {
      const j=diagram.length*2,lo=pairs[j],hi=pairs[j+1];
      if (site<0||site>=22||lo>=diagram.length+2||hi>=diagram.length+2) throw Error("Invalid right diagram");
      diagram.push([site,lo,hi]);
    }
  }
  if (diagram.length!==9824 || words.length!==265779 || pairs.length!==2*diagram.length) throw Error("Input dimensions differ");
  return {words,diagram};
}

export function certificateStreams() {
  return {
    nodes:integers(checkedBytes("./near19-omissions.bin","c2e6514bcb5147e5d683a5860a98d96ff5609b1e97fdddf68a079fc6d261e3a7")),
    roots:integers(checkedBytes("./near19-roots.bin","da54c30b4dd17afe0240c220ea75025e9854f202ab341b2642ace8541ef66b10")).map(r=>r-1)
  };
}
