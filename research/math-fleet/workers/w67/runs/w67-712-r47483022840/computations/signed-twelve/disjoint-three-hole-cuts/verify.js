"use strict";
const fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib"),assert=require("node:assert/strict"),crypto=require("node:crypto");
const read=name=>fs.readFileSync(path.join(__dirname,name));
const roster=zlib.gunzipSync(read("parents.txt.gz")).toString("utf8");
assert.equal(crypto.createHash("sha256").update(roster).digest("hex"),"ee5600b9ab7631ccac7d97aeea7af234613c3fc11cde59b3485be72c3522a7a8");
const triples=[];
for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let k=j+1;k<10;k++)triples.push((1<<i)|(1<<j)|(1<<k));
const parents=roster.trim().split("\n").map(word=>{
  assert.equal(word.length,120);
  const ordinary=triples.filter((_,index)=>word[index]==="1");
  assert.equal(ordinary.length,72);
  return ordinary;
});
assert.equal(parents.length,1454);
const records=[];let allRows=0;
for(const line of read("orientations.tsv").toString("utf8").trim().split("\n")){
  const values=line.split(/\s+/).map(Number),index=values.shift(),rows=values;
  assert.equal(rows.length,10);
  const ordinary=new Set(parents[index]),holes=[];
  for(let i=0;i<10;i++){
    assert.equal(rows[i]&(1<<i),0);
    for(let j=0;j<i;j++)assert.ok(!((rows[i]&(1<<j))&&(rows[j]&(1<<i))));
  }
  for(const triple of triples){
    let forks=0;
    for(let bits=triple;bits;bits&=bits-1){
      const bit=bits&-bits,v=31-Math.clz32(bit),other=triple^bit;
      if((rows[v]&other)===other)forks++;
    }
    assert.ok(forks<=1);assert.ok(!(forks&&ordinary.has(triple)));
    if(!forks&&!ordinary.has(triple))holes.push(triple);
  }
  assert.equal(holes.length,3);allRows++;
  if((holes[0]&holes[1])||(holes[0]&holes[2])||(holes[1]&holes[2]))continue;
  const isolated=1023^(holes[0]|holes[1]|holes[2]),iso=31-Math.clz32(isolated);
  assert.equal(isolated,1<<iso);
  records.push({index,rows,holes,iso});
}
assert.equal(allRows,3989);assert.equal(records.length,2299);
const primary=require("./primary.js"),independent=require("./independent.js");
const first=JSON.parse(read("primary.json").toString("utf8"));
const second=JSON.parse(read("independent.json").toString("utf8"));
for(let i=0;i<records.length;i++){
  const record=records[i];
  assert.deepEqual(primary.runHighParent(record,parents[record.index]),first.results[i]);
  assert.deepEqual(independent.verifyHighParent(record,parents[record.index]),second.results[i]);
}
const arithmetic=require("./blank-four.js").verifyBlankFourArithmetic();
assert.deepEqual(arithmetic,JSON.parse(read("blank-four-arithmetic.json").toString("utf8")));
console.log(JSON.stringify({status:"PASS",ordinaryParents:1454,allRows,disjoint:records.length,primary:first.total,independent:second.total,blankFour:arithmetic},null,2));
