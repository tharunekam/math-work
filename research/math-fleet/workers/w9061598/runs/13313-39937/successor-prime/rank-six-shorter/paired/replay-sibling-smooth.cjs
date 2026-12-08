"use strict";
const assert=require("node:assert/strict");
require("./replay-descendant.cjs");
const {smoothCompanion}=require("../../fixed-primary-overlap/smooth-companion.cjs");
const opts=require("../../fixed-primary-overlap/complete.json").finalPairOptions.filter(z=>z.kind==="sibling");
const fixed=require("./descendant-fixed.json"), words=require("./words.json");
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
const out=[],hp=[new Set(),new Set()];
for(const row of opts)for(const[i,base]of [13313,39937].entries()){
 const allowed=fixed.out.find(z=>z.b===base).eligible,N=(BigInt(base)**64n+1n)/2n;
 let ds=[1n];for(const t of allowed)ds.push(...ds.map(x=>x*BigInt(t)));
 for(const [one,two] of [[1,0],[0,1],[1,1]]){
  const j=BigInt(row.j),j2=BigInt(row.j2),at1=(j-1n)**BigInt(one)*(j2-1n)**BigInt(two);
  const eps=(one+two)%2?-1n:1n;
  const valid=ds.filter(D=>at1*D%1024n===1n&&[1n,3n,9n].includes((2n*at1*D-1n)%13n));
  const products=valid.map(D=>({D:String(D),gcd:String(gcd(C,N-1n+2n*eps*D))}));
  assert.ok(products.every(z=>z.gcd==="1"));assert.equal(gcd(C,N-1n),1n);
  if(valid.length){let t=[1n];for(const q of words.tips)if(BigInt(q)%4n===1n)t.push(...t.map(x=>x*BigInt(q)));for(const x of t)hp[i].add(String(x));}
  out.push({j:row.j,j2:row.j2,base,one,two,products});
 }
}
const smooth=hp.map((s,i)=>smoothCompanion([13313,39937][i],[...s]));
assert.deepEqual({out,smooth},require("./sibling-smooth.json"));
console.log(out.length,"sibling/source assignments;",out.filter(x=>x.products.length).length,"have nonempty D lists;",smooth.map(x=>x.exactDivisions),"companion divisions");
