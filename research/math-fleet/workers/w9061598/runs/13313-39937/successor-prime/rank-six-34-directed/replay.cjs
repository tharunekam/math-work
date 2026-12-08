"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {readRows}=require("../rank-six-prefix36-inputs/decode.cjs");
function tighten(rows,model,boundary,continuation){
 const result=[],find=new Map(boundary.forced.map(z=>[z.i,z]));
 for(const row of continuation.records){const f=find.get(row.i),low=BigInt(f.lower),prefix=rows[row.i],orig=row.named.map(BigInt),count=orig.length;
  let left=0,right=count,cut=(1n<<BigInt(f.cutPower))-1n,upper=BigInt(f.upper);
  while(left<right){const index=Math.floor((left+right)/2),q=orig[index],estimate=model.bound(prefix,q).upper;
   if(estimate<low){right=index;cut=q;upper=estimate}else left=index+1;}
  if(row.forms.length){let a=1n<<56n,b=cut;
   if(a<b){for(let n=0;n<14&&a<b;n++){const m=(a+b)/2n,estimate=model.bound(prefix,m).upper;if(estimate<low){b=m;cut=m;upper=estimate}else a=m+1n;}}
  }
  const forms=[];for(const z of row.forms){const j=BigInt(z.j),last=(cut/j-13313n)/39936n;
    if(BigInt(z.firstK)<=last)forms.push({...z,lastK:String(last<BigInt(z.lastK)?last:BigInt(z.lastK))});}
  const named=orig.filter(x=>x<cut).map(String);
  if(upper>=low)throw Error("invalid final cutoff");
  result.push({i:row.i,cut:String(cut),upper:String(upper),lower:String(low),named,forms});
 }
 return {start:boundary.start,end:boundary.end,records:result};
}
module.exports={tighten};
if(require.main===module){
 const rows=readRows().filter(r=>r.length===34);
 const src=fs.readFileSync(path.join(__dirname,"../wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0];
 assert.equal(src.split("const rFloor=1n<<48n").length,2);
 const factory=Function(src.replace("const rFloor=1n<<48n","const rFloor=1n<<51n")+"\nreturn makeWideTail")();
 const read=(dir,n)=>JSON.parse(fs.readFileSync(path.join(__dirname,dir,n),"utf8"));
 let next=0,excluded=0,named=0,symbolic=0;
 for(const file of fs.readdirSync(__dirname).filter(f=>/^range-\d+\.json$/.test(f)).sort()){
  const bounds=read("../rank-six-34-boundaries",file),before=read("../rank-six-34-continuations",file),expected=read(".",file);
  assert.equal(bounds.start,next);const actual=tighten(rows,factory({rank:6,minRRoot:2**56}),bounds,before);assert.deepEqual(actual,expected);next=bounds.end;
  for(const z of actual.records){if(!z.named.length&&!z.forms.length)excluded++;named+=z.named.length;if(z.forms.length)symbolic++}
 }
 if(process.argv.includes("--complete"))assert.equal(next,rows.length);
 console.log(JSON.stringify({next,excluded,named,symbolic}));
}
