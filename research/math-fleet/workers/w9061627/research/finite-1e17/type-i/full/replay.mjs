import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const base = new URL("./", import.meta.url);
const load = name => readFileSync(new URL(name, base));
const hex = bytes => createHash("sha256").update(bytes).digest("hex");
const manifest = JSON.parse(load("manifest.json"));
const keys = readFileSync(process.argv[2]);
if (hex(keys) !== manifest.full_index_stream_sha256) throw Error("canonical index stream mismatch");
const indices = keys.toString("ascii").trim().split("\n").map(BigInt);
if (indices.length!==manifest.canonical_survivors || indices[0]!==0n) throw Error("index envelope");
const dictionaryBytes = load("dictionary.json");
if (hex(dictionaryBytes)!==manifest.dictionary_sha256) throw Error("dictionary hash");
const dictionary = JSON.parse(dictionaryBytes).map(row=>row.map(BigInt));
let cursor=0;
for (const item of manifest.chunks) {
  if(cursor!==item.first_index) throw Error("out-of-order chunk");
  const data=load(item.file);
  if(hex(data)!==item.base64_file_sha256) throw Error("code hash");
  const codes=Buffer.from(data.toString("ascii").trim(),"base64");
  if(codes.length!==item.uleb128_bytes) throw Error("code length");
  let off=0;
  for(let i=0;i<item.count;++i) {
    if(off>=codes.length) throw Error("missing code");
    let id=codes[off++];
    if(id>=128) {
      if(off>=codes.length||codes[off]===0||codes[off]>=128) throw Error("invalid second byte");
      id=(id-128)+128*codes[off++];
    }
    if(id>=dictionary.length) throw Error("bad dictionary index");
    const [a,d,f,e]=dictionary[id], k=indices[++cursor], p=278460n*k+1n;
    if(k<=indices[cursor-1]||p>BigInt(manifest.bound)||a<1n||d<1n||f<1n||e<1n) throw Error("domain");
    const m=5n*a*d;
    if(f*e!==a*m+1n || (p+f)%m!==0n) throw Error("Type-I divisibility for "+p);
    const c=(p+f)/m, h=c*e-a, x=a*h*d*p, y=a*c*d, z=h*c*d;
    if(x<=0n||y<=0n||z<=0n||5n*x*y*z!==p*(x*y+x*z+y*z)) throw Error("three-denominator identity for "+p);
  }
  if(off!==codes.length) throw Error("unused trailing tokens");
}
if(cursor!==manifest.nonunit_survivors || cursor+1!==indices.length) throw Error("omitted canonical index");
console.log(JSON.stringify({bound:manifest.bound,positive_type_i:cursor,distinct_tuples:dictionary.length,unit_index:0,index_sha256:hex(keys)}));
