"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const read=x=>JSON.parse(fs.readFileSync(path.join(__dirname,x),"utf8"));
const old=read("rank-six-34-low.json"),late=read("rank-six-late-candidates.json"),expected=read("rank-six-all-thirty-four.json");
const rows=[...old.boundary33.map(x=>x.map(String)),...late.shapes.map(x=>x.row)];
assert.equal(old.completed34,36620);assert.equal(rows.length,616);
let src=fs.readFileSync(path.join(__dirname,"wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0];
for(const [from,to] of [["const rFloor=1n<<48n","const rFloor=1n<<50n"],["10321n**4n","10321n**6n"]]){assert.equal(src.split(from).length,2);src=src.replace(from,to)}
const {makeWideTail,lowerForPrefix}=Function(src+"return {makeWideTail,lowerForPrefix}")(),model=makeWideTail({rank:6,minRRoot:2**55});
const forced=[],over=[],weak=[],freq={};
for(const [i,row] of rows.entries()){
 let a=4194304n,b=4196191n;
 for(const v of row){const q=BigInt(v);a*=q+1n;b*=q}
 if(a>=b){over.push(i);continue}
 const lo=lowerForPrefix(row,6);let hit=false;
 for(let power=51;power<=80;power++){const upper=model.bound(row,(1n<<BigInt(power))-1n).upper;
  if(upper<lo){forced.push({i,power,lower:String(lo),upper:String(upper)});freq[power]=(freq[power]??0)+1;hit=true;break}}
 if(!hit)weak.push(i);
}
assert.deepEqual({forced,over,weak,freq,completeBelow2p50:36620,known33:rows.length},expected);
assert.deepEqual(weak,[]);console.log("Every compatible exceptional rank-six profile requires 34 additional simple primes below 2^59.");
