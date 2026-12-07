import {readFileSync} from "node:fs";
function supersets(required, opposite=0n) {
  const flags=Array.from({length:45},(_,i)=>1n<<BigInt(i));
  function free(word) {
    for(let d=1n;d<=29n;d++) {
      const pairs=word&(word>>d);
      if(pairs&(pairs>>(2n*d)))return false;
    }
    return true;
  }
  if(!free(opposite|(required<<45n)))throw Error("Initial support is not free");
  const available=flags.map((flag,i)=>[flag,i]).filter(([flag])=>
    !(required&flag)&&free(opposite|((required|flag)<<45n)));
  const words=[];
  function visit(index,word){
    if(index===available.length){words.push(word);return;}
    visit(index+1,word);
    const more=word|available[index][0];
    if(free(opposite|(more<<45n)))visit(index+1,more);
  }
  visit(0,required);
  words.sort((a,b)=>Number(a-b));
  const histogram={};
  for(const word of words){
    const size=word.toString(2).replace(/0/g,"").length;
    histogram[size]=(histogram[size]??0)+1;
  }
  return {required:String(required),opposite:String(opposite),
    possible:available.reduce((w,[flag])=>w|flag,required).toString(),
    initial_available:available.map(x=>x[1]),count:words.length,histogram,words:words.map(String)};
}

function entireFamily(records) {
  const core=23779921756443n;
  const [empty,maximal,first,second]=records;
  if(empty.core!==Number(core)||empty.demand!==20||empty.completions.length||
      maximal.core!==Number(core)||maximal.demand!==19)throw Error("Unexpected original fibres");
  const all=supersets(core);
  const population=w=>BigInt(w).toString(2).replace(/0/g,"").length;
  if(Math.max(...all.words.map(population))!==22)throw Error("Right maximum mismatch");
  const rows=maximal.completions.map(left=>supersets(core,BigInt(left)));
  if(rows.some(row=>row.words.some(w=>population(w)>21)))throw Error("Counterexample");
  const tops=all.words.filter(w=>population(w)===22);
  if(JSON.stringify(tops)!==JSON.stringify([String(first.core),String(second.core)]))
    throw Error("Dense rights differ");
  const winners=[];
  for(const r of rows)for(const w of r.words)if(population(w)===21)winners.push([r.opposite,w]);
  for(const d of [first,second]){
    if(d.demand!==18)throw Error("Unexpected dense threshold");
    for(const l of d.completions)winners.push([String(l),String(d.core)]);
  }
  const witnesses=winners.map(([l,r])=>{
    const word=BigInt(l)|(BigInt(r)<<45n);
    if(population(word)!==40||(BigInt(r)&core)!==core)throw Error("Invalid witness header");
    for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++)
      if([0,1,2,3].every(i=>(word>>BigInt(a+i*d))&1n))throw Error("Witness has a progression");
    return {left:l,right:r,board:String(word),one_based_positions:Array.from({length:90},(_,i)=>i+1)
      .filter(i=>(word>>BigInt(i-1))&1n)};
  });
  if(witnesses.length!==2)throw Error("Unexpected maximizer count");
  return {status:"VERIFIED_NATIVE",right_support:String(core),right_support_size:18,maximum_total:40,
    witnesses,all_right_completions:all,at_maximum_left:rows,
    dense_right_classifications:[first,second].map(x=>({right:x.core,left:x.completions,
      dimacs_sha256:x.dimacs_sha256,trace_sha256:x.sha256,resolutions:x.resolutions})),
    ordinary_kernel_status:"PENDING",global_upper_40_verified:false};
}
const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url)));
const ids=["r23779921756443","e23779921756443","d32584605761851","d32588899680571"];
const actual=entireFamily(ids.map(id=>read("./data/"+id+".json")));
const expected=read("./entire-family.json");
for(const [key,value] of Object.entries(actual))if(JSON.stringify(value)!==JSON.stringify(expected[key]))
  throw Error("Mismatch in "+key);
console.log(JSON.stringify({maximum:actual.maximum_total,boards:actual.witnesses.map(w=>w.board)}));
