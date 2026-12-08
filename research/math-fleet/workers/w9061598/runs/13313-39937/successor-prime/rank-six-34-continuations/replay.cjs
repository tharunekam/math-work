"use strict";
const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const {readRows}=require("../rank-six-prefix36-inputs/decode.cjs");
const {makeWideTail}=require("../wide-fixed-rank-tail.cjs");
function continuations(rows, model, bounds) {
 const minimum=1n<<50n, rFloor=1n<<51n, rootFloor=1n<<56n, stride=39936n, residue=13313n;
 const fixed=[10321n,13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 const records=[];
 for(const {i,cutPower} of bounds.forced){
  const row=rows[i].map(BigInt),high=(1n<<BigInt(cutPower))-1n;
  if(high>=2n*fixed[0]**6n-1n||high>=2n*fixed.at(-1)-1n||high>1n<<85n)throw Error("named monomial enumeration incomplete");
  let numerator=4194304n,denominator=4196191n,tips=[31n,223n,607n];
  for(const q of row){numerator*=q+1n;denominator*=q;tips=[...tips.filter(p=>(q+1n)%p!==0n),q]}
  const raw=model.candidates(row,minimum,high);
  const named=raw.filter(q=>numerator*(q+1n)<denominator*q).map(String),forms=[];
  const limit=(high+1n)/(rFloor+1n);
  if(limit>=rFloor||limit>262144n)throw Error("unexpected multiplier range");
  for(let j=2n;j<=limit;j+=2n){
   if(j%3n!==1n||gcd(j*residue-1n,stride)!==1n)continue;
   let m=j;while(m%2n===0n)m/=2n;
   for(const p of fixed)while(m%p===0n)m/=p;
   for(const p of tips)if(m%p===0n)m/=p;
   if(m!==1n)continue;
   let low=(rootFloor+1n)/j;if(low<rFloor)low=rFloor;
   const upper=(high+1n)/j,first=(low-residue)/stride+1n,last=(upper-residue)/stride;
   if(first<=last)forms.push({j:String(j),firstK:String(first),lastK:String(last)});
  }
  records.push({i,cutPower,rawNamed:raw.length,named,forms});
 }
 return {start:bounds.start,end:bounds.end,records};
}
module.exports={continuations};
if(require.main===module){
 const rows=readRows().filter(row=>row.length===34);
 const read=(dir,n)=>JSON.parse(fs.readFileSync(path.join(__dirname,dir,n),"utf8"));
 let next=0;const counts={excluded:0,namedOnly:0,symbolicOnly:0,both:0};
 for(const name of fs.readdirSync(__dirname).filter(n=>/^range-\d+\.json$/.test(n)).sort()){
  const input=read("../rank-six-34-boundaries",name),output=read(".",name);
  assert.equal(input.start,next);
  const model=makeWideTail({rank:6,minRRoot:2**56});
  assert.deepEqual(continuations(rows,model,input),output);
  for(const r of output.records){const tag=r.named.length?(r.forms.length?"both":"namedOnly"):(r.forms.length?"symbolicOnly":"excluded");counts[tag]++}
  next=input.end;
 }
 if(process.argv.includes("--complete"))assert.equal(next,5720);
 console.log(JSON.stringify({checked:next,counts},null,2));
}
