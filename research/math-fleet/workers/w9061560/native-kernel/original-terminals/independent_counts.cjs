/* Independently count absent colors in every legal 15-term progression on the original proof boards.
   node independent_counts.cjs PARTITION
*/
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const makeIndependent=function makeIndependent(laneCount) {
  const cell=(1n<<218n)-1n;
  const unit=((1n<<(512n*BigInt(laneCount)))-1n)/((1n<<512n)-1n);
  const M=unit*cell;
  const shifted=(v,j)=> (v>>BigInt(j))&M;
  function spread(start,d) {
    const two=start|(start<<BigInt(d));
    const four=two|(two<<BigInt(2*d));
    const eight=four|(four<<BigInt(4*d));
    return (eight|(four<<BigInt(8*d))|(two<<BigInt(12*d))|(start<<BigInt(14*d)))&M;
  }
  function critical(blue,red,d,needTwo) {
    const valid=shifted(M,14*d);
    let bit0=0n,bit1=0n,bit2=0n,bit3=0n,existingRed=0n;
    for(let i=0;i<15;i++){
      const miss=valid&~shifted(blue,i*d);
      const c0=bit0&miss;bit0^=miss;
      const c1=bit1&c0;bit1^=c0;
      const c2=bit2&c1;bit2^=c1;bit3^=c2;
      if(needTwo)existingRed|=shifted(red,i*d);
    }
    if(needTwo){
      const two=valid&bit1&~(bit0|bit2|bit3|existingRed);
      return spread(two,d)&~(blue|red);
    }
    const atMostOne=valid&~(bit1|bit2|bit3);
    return spread(atMostOne&~bit0,d)|(spread(atMostOne&bit0,d)&~blue);
  }
  function step(red,blue) {
    let b=blue,r=red;
    for(let d=1;d<=108;d++){
      const mid=shifted(red,d),last=shifted(red,2*d);
      b|=(mid&last)|((red&last)<<BigInt(d))|((red&mid)<<BigInt(2*d));
    }
    b&=M;
    for(let d=1;d<=15;d++)r|=critical(b,red,d,false);
    return [r&M,b];
  }
  function pick(red,blue) {
    const unknown=M&~(red|blue);
    let candidates=0n;
    for(let d=1;d<=15;d++)candidates|=critical(blue,red,d,true);
    const has=((M+candidates)>>218n)&unit;
    const chosen=candidates|(unknown&((unit-has)*cell));
    return chosen&((unit<<218n)-chosen);
  }
  return {step,pick};
};
const original=fs.readFileSync(path.join(__dirname,"replay_forest.cjs"),"utf8");
const sha=data=>crypto.createHash("sha256").update(data).digest("hex");
if(sha(original)!=="363bb8f5e15ce23f67d9359482d76676ffc62cc09f62f28eac1952bf4d5b08e9")
  throw Error("Unexpected original packet decoder source");
const first=original.indexOf("const makeLaneOps = "),last=original.indexOf("\nconst bulkReplay =",first);
if(first<0||last<0)throw Error("Missing lane implementation boundaries");
const combined=original.slice(0,first)+"const makeLaneOps = "+makeIndependent.toString()+";"+original.slice(last);
const run=new Function(combined.slice(0,combined.indexOf("if (typeof module"))+
  "\nreturn {runProfile,labels,fixedSources};")();
const saved=JSON.parse(fs.readFileSync(path.join(__dirname,"forest-replay.json"),"utf8"));
const roots={};
for(const role of Object.keys(run.fixedSources)){
  const name="Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1."+role+".lean";
  const data=fs.readFileSync(path.join(process.argv[2],"proofs",name));
  const blob=crypto.createHash("sha1").update(Buffer.from("blob "+data.length+"\0")).update(data).digest("hex");
  if(blob!==run.fixedSources[role])throw Error("Wrong Lean source for "+role);
  roots[role]=data.toString("utf8");
}
let leaves=0,propagations=0,selections=0;
for(let profile=0;profile<15;profile++){
  const row=run.runProfile(roots[run.labels[profile][0]],profile);
  if(JSON.stringify(row)!==JSON.stringify(saved.profiles[profile]))throw Error("Disagreement for profile "+profile);
  leaves+=row.leaves;propagations+=row.propagation_calls;selections+=row.selection_calls;
  console.log(JSON.stringify({profile,leaves:row.leaves,open:row.open}));
}
console.log(JSON.stringify({leaves,propagations,selections,open:0}));
