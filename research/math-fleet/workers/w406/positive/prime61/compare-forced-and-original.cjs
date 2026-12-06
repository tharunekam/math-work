"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),assert=require("node:assert/strict");
const {census,ROOT43}=require("./census-registered43.cjs");

function compare(numerical) {
  const {Reader,check,packet,rootSmall,branch61}=numerical;
  const key=s=>[s.level,s.b,s.c,s.D,s.X.join(",")].join("|");
  const remaining=new Set();
  const required=census(ROOT43,1000000000,(s,k)=>remaining.add(k));
  assert.equal(required.states,201872);
  const examined=new Set();
  let matched=0,arithmetic=0;
  function state(x) {
    const k=key(x);assert(!examined.has(k),"Duplicate original state "+k);
    examined.add(k);
    if(remaining.delete(k))++matched;
  }
  function row(st,w) {
    state(st);assert(check(st,w));++arithmetic;
  }

  row(rootSmall.root.state,rootSmall.root.witness);
  rootSmall.complete_child_witnesses.forEach(item=>row(item.state,item.witness));
  const pending=[rootSmall.root.witness.children.find(x=>x.b===61)];
  for(const stored of branch61) {
    const st=pending.pop();assert(st);
    if(stored===0) {
      row(st,{terminal:true,children:[]});
      continue;
    }
    const [z,H,e,scale,rate,costs,codes]=stored;
    const children=codes.map(([k,j,mask])=>{
      const product=st.X.reduce((v,f,i)=>mask&(1<<i)?v*BigInt(f):v,1n);
      const q=Number((product*3n**BigInt(j)<<BigInt(k))-1n);
      assert(Number.isSafeInteger(q));
      return {level:st.level-1,b:q,c:st.c-j,D:(BigInt(st.D)<<BigInt(k)).toString(),
              X:st.X.filter((_,i)=>!(mask&(1<<i))).concat(q).sort((a,b)=>a-b)};
    });
    row(st,{z,H,e,scale,rate,costs,children});pending.push(...children);
  }
  assert.equal(pending.length,0);
  const reader=new Reader(packet),stack=[{st:rootSmall.root.witness.children.find(x=>x.b===47),prior:null}];
  let count47=0;
  while(stack.length) {
    const {st,prior}=stack.pop(),w=reader.step(st,prior);
    row(st,w);
    ++count47;
    for(let i=w.children.length-1;i>=0;--i)stack.push({st:w.children[i],prior:w.z});
  }
  const final=reader.position();
  assert.deepEqual(final,{bit:1300618,byte:65207,index:278368,next:-1});
  assert.equal(count47,369516);assert.equal(branch61.length,3080);
  assert.equal(matched,required.states);assert.equal(remaining.size,0);
  return {scope:"Independent exact local-price lower bounds checked against the complete original W114 state inventory",
    registered_original_states:examined.size,original_47:count47,original_61:branch61.length,
    other_original_states:rootSmall.complete_child_witnesses.length+1,
    required_states:required.states,required_found:matched,missing_required_states:remaining.size,
    original_arithmetic_checks:arithmetic,original_packet_end:final};
}

module.exports={compare};
if(require.main===module) {
  const dir=path.resolve(process.argv[2]);
  const blobs={"47-policy.json":"9c250b5134eac4519d92b26c869b4afc2397b604",
    "47-replay.cjs":"f7565221262eea8ff7b0b0d4b25f0d69d8c82adb","high47.cjs":"05a92e9e9707276fca3c6b7c52c29e6a97b84537",
    "branch61-certificate.jsonl":"e7007becc6d07a457e6544fe467521f018c5cd7d",
    "root-and-four-closed-children.json":"ba21e52a2d5c7a0ef4aee9cd9ae2134de20438b9"};
  Object.assign(blobs,{"compact47.cjs":"41ebb7115bcf61d9f8d98995deb3025eb98b0f9d","high_horizon.cjs":"3c539a1ed30c7160924bae83f4bbadab5a916f3f","linear_prices.cjs":"92f0de7c3a0265fad4110cdfbfa2bb65715e2047"});
  for(const [name,expected] of Object.entries(blobs)){
    const bytes=fs.readFileSync(path.join(dir,name));
    assert.equal(crypto.createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex"),expected);
  }
  const load=name=>fs.readFileSync(path.join(dir,name),"utf8");
  const inputs={Reader:require(path.join(dir,"47-replay.cjs")).Reader,check:require(path.join(dir,"high47.cjs")).check,
    packet:JSON.parse(load("47-policy.json")),rootSmall:JSON.parse(load("root-and-four-closed-children.json")),
    branch61:load("branch61-certificate.jsonl").trim().split("\n").map(JSON.parse)};
  console.log(JSON.stringify(compare(inputs),null,2));
}
