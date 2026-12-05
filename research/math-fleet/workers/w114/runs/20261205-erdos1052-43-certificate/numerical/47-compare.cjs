"use strict";
const fs=require("node:fs"),crypto=require("node:crypto"),zlib=require("node:zlib"),readline=require("node:readline");
const {Reader}=require("./47-replay.cjs"),{check}=require("./high47.cjs");
const digest=x=>crypto.createHash("sha256").update(x).digest("hex");
const key=st=>JSON.stringify([st.level,String(st.b),st.c,String(st.D),st.X.map(String)]);
const shape=w=>w.terminal?"terminal":JSON.stringify([String(w.z),String(w.H),w.e,String(w.scale),w.children.map(key)]);
async function main() {
  const [packetFile,archiveFile]=process.argv.slice(2),source=new Map();
  const packetBytes=fs.readFileSync(packetFile),packet=JSON.parse(packetBytes);
  const compressed=crypto.createHash("sha256"),raw=crypto.createHash("sha256"),reconstruction=crypto.createHash("sha256");
  const input=fs.createReadStream(archiveFile), uncompressed=zlib.createGunzip();
  input.on("data",s=>compressed.update(s));uncompressed.on("data",s=>raw.update(s));input.pipe(uncompressed);
  for await(const line of readline.createInterface({input:uncompressed,crlfDelay:Infinity})){
    const {state,witness}=JSON.parse(line),k=digest(key(state));
    if(source.has(k))throw Error("Duplicate original state");
    source.set(k,digest(shape(witness)));
  }
  const initial=source.size,start={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]};
  const stack=[{state:start,parentZ:null}],reader=new Reader(packet);let count=0;
  while(stack.length){
    const {state,parentZ}=stack.pop(),witness=reader.step(state,parentZ),k=digest(key(state));
    if(!check(state,witness))throw Error("Price or coverage fails "+key(state));
    if(source.get(k)!==digest(shape(witness)))throw Error("Original cutoff, horizon, exponent, scale or child set differs "+key(state));
    source.delete(k);reconstruction.update(JSON.stringify({state,witness})+"\n");++count;
    for(let i=witness.children.length-1;i>=0;--i)stack.push({state:witness.children[i],parentZ:witness.z});
  }
  const p=reader.position();
  if(count!==369516||source.size!==0||count!==initial||p.bit!==packet.header.bit_length||p.byte!==reader.sparse.length||p.next!==-1||p.index!==packet.header.nonterminals)throw Error("Incomplete source comparison");
  console.log(JSON.stringify({rows:count,original_gzip_sha256:compressed.digest("hex"),original_jsonl_sha256:raw.digest("hex"),
    packet_bytes:packetBytes.length,packet_sha256:digest(packetBytes),reconstructed_jsonl_sha256:reconstruction.digest("hex"),final_position:p}));
}
main().catch(error=>{console.error(error.stack);process.exitCode=1;});
