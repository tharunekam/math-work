"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {result,inputs}=require("../finite-replay.cjs");
const root=path.resolve(__dirname,"../.."),source=fs.readFileSync(path.join(root,"wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0].replace("const rFloor=1n<<48n","const rFloor=1n<<52n");
const create=Function(source+";return makeWideTail")();
const cases=result.flatMap(x=>(x.named||[]).map(q=>[x.index,q]));assert.equal(cases.length,10925);
function classifyNamedPrefix(row, model, support = 45) {
  const primes = row.map(BigInt);
  const start = primes.at(-1) + 1n;
  const repeated = [13313n, 39937n, 1238926361552897n,
    93461639715357977769163558199606896584051237541638188580280321n];
  const powers = [2n ** 3328n, repeated[0] ** 64n, repeated[1] ** 64n,
    repeated[2] ** 8n, repeated[3] ** 2n, 2n ** 104n];
  let a = 4194304n, b = 4196191n;
  let tips = [31n, 223n, 607n];
  for (const p of primes) {
    a *= p + 1n;
    b *= p;
    tips = tips.filter(q => (p + 1n) % q !== 0n);
    tips.push(p);
  }
  let A = a, B = b;
  for (const value of powers) {A *= value + 1n; B *= value;}
  if (A >= B || a >= b) throw Error("nonpositive prefix deficit");
  const slots = BigInt(support - 6 - 7 - row.length);
  const finite = slots * B / (B - A) + 1n;
  const lower = (B - A) * 10n ** 26n / B;
  if (finite <= start) return {decision:"finite exclusion",finite:String(finite)};
  if (finite >= 2n * 13313n ** 6n - 1n || finite >= 2n ** 85n)
    throw Error("the original named generator does not cover the finite bound");
  const firstUpper = model.bound(primes,start).upper;
  if (firstUpper < lower)
    return {decision:"tail exclusion",lower:String(lower),upper:String(firstUpper)};
  const candidates = model.candidates(primes,start,finite - 1n)
    .filter(q => a * (q+1n) < b*q);
  let cut = finite, upper = null;
  let lo = 0, hi = candidates.length;
  while (lo < hi) {
    const mid = Math.floor((lo+hi)/2);
    const q = candidates[mid], price = model.bound(primes,q).upper;
    if(price < lower) {cut=q; upper=price; hi=mid;} else lo=mid+1;
  }
  const qMin = start > 2n ** 56n ? start : 2n ** 56n;
  lo=qMin; hi=cut;
  for (let pass=0; pass<10 && lo<hi; pass++) {
    const mid=(lo+hi)/2n,price=model.bound(primes,mid).upper;
    if(price<lower) {cut=mid;upper=price;hi=mid;} else lo=mid+1n;
  }
  const rMin = 2n ** 52n + 1n, step=39936n, r0=13313n, maxJ=cut/rMin;
  if(cut>=rMin*rMin-1n)throw Error("multiple residual powers are possible");
  let odds=[1n];
  for(const p of repeated){
    const previous=odds.slice();
    for(const d of previous)for(let n=d*p;n<=maxJ;n*=p)odds.push(n);
  }
  for(const p of tips){
    const previous=odds.slice();
    for(const d of previous)if(d*p<=maxJ)odds.push(d*p);
  }
  const js=new Set();
  for(const d of odds)for(let j=2n*d;j<=maxJ;j*=2n)js.add(j);
  const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x;};
  const forms=[];
  for(const j of [...js].sort((x,y)=>x<y?-1:x>y?1:0)){
    if(j%3n!==1n||gcd(j*r0-1n,step)!==1n)continue;
    const low=(qMin+j)/j;
    const lowerR=low>rMin?low:rMin, upperR=cut/j;
    if(lowerR>upperR)continue;
    const l=(lowerR-r0+step-1n)/step,h=(upperR-r0)/step;
    if(l>h)continue;
    if(j*(r0+step*l)-1n<qMin||j*(r0+step*h)-1n>=cut)throw Error("endpoint");
    forms.push({j:String(j),firstK:String(l),lastK:String(h)});
  }
  const named=candidates.filter(q=>q<cut).map(String);
  if(cut!==finite && (upper===null || upper>=lower))throw Error("unproved stricter cutoff");
  return {decision:named.length||forms.length?"enumerated":"empty",
    finite:String(finite),cut:String(cut),lower:String(lower),
    upper:upper===null?null:String(upper),named,forms};
}
function run(start,end){const model=create({rank:5,minRRoot:2**56}),records=[];for(let i=start;i<end;i++){const [parent,q]=cases[i];records.push({index:i,parent,q,...classifyNamedPrefix([...inputs[parent].row,q],model)});}return {start,end,records};}
if(require.main===module){const start=Number(process.argv[2]||0),end=Number(process.argv[3]||Math.min(start+100,cases.length)),out=run(start,end);const file=path.join(__dirname,"range-"+String(start).padStart(5,"0")+".json");if(fs.existsSync(file))assert.deepEqual(out,JSON.parse(fs.readFileSync(file)));console.log(JSON.stringify(out));}
module.exports={cases,run};
