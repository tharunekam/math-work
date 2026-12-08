"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {confirmedFront,pairedCases,freeCharge}=require("./verify-lower.cjs");
const {boundedTipValuations}=require("./tip-valuations.cjs");
const {universe}=require("./exclude-large-residual.cjs");
const {charges,terminalBudget}=require("./two-spare-rows.cjs");
const {cohort}=require("./lower-frontier.cjs");
const {binarySource}=require("./binary-semiprime.cjs");
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
function validate(row,bits) {
  const binary=[];
  if(row.twoSpare){
    const W=freeCharge(row.low,row.tips),valuation=boundedTipValuations(row.tips);
    assert(valuation.every(z=>z.zeros===0));
    assert(W>438+490 && W-490>=128 && W-(bits+7)-8>=1024);
    const floor=String(1n<<BigInt(bits-2)),max=String((1n<<BigInt(bits-1))-1n);
    const cases=pairedCases(row.tips,bits);
    assert.deepEqual({index:row.i,floor,max,cut:bits+7,cases,valuation},
      read("two-affine-r"+(bits-2)+"-profile-"+row.i+".json"));
    if(row.singlePossible){
      assert(!terminalBudget(row.low,bits,bits+7,()=>false).possible);
      const budget=3329-989-charges(row.low).v,mm=valuation.map(v=>v.max);
      // One free affine prime can enter at most one variable cofactor. Its
      // 128-bit zero residue is excluded by the just-verified signed scans.
      assert(budget-8-127-Math.max(...mm)>1523);
      // If C and one selected variable secondary both need spare vertices,
      // the latter's necessary valuation entails a signed congruence.
      assert(budget-8-Math.max(...mm)-1523>=128);
      // For a selected fixed secondary, its fixed-donor bound cancels.
      assert(budget-8-mm[0]-mm[1]>1523);
      for(const d of [null,4,16,64,256]) binary.push({tag:"base-"+String(d??0),tips:row.tips,d,valuation});
    }
  }
  function add(tag,low,tips){
    const valuation=boundedTipValuations(tips);
    assert(valuation.every(z=>z.zeros===0));
    assert(3329-989-charges(low).v-valuation[0].max-valuation[1].max>1523);
    binary.push({tag,tips,d:null,valuation});
  }
  if(row.binary)add("complete",row.low,row.tips);
  for(const q of row.first.filter(z=>z.binary))add(q.q,[...row.low,q.q],[...row.tips.filter(t=>!q.tips.includes(t)),q.q]);
  assert(!row.first.some(q=>q.twoSpare||q.descendants.some(u=>u.twoSpare||u.binary)));
  if(binary.length){
    const output=binary.map(v=>({index:row.i,...v,result:binarySource(v.tips,v.d,bits-2,bits-1,0,16)}));
    assert(output.every(z=>z.result.kept.length===0));
    assert.deepEqual(output,read("binary-r"+(bits-2)+"-profile-"+row.i+".json"));
  }
}
function prove65(){
  const previous=["saturated-r71.json","signed-cofactor-r70.json","semiprime-r69.json","two-spare-r68.json","binary-rows-r67.json","lower-r66.json"].map(read);
  const names=[...universe,...previous.flatMap(z=>(z.separation??z).extra)];
  const result=cohort(confirmedFront(67),67,names,previous.at(-1).separation.fixed);
  assert.deepEqual(result,read("lower-r65.json"));
  for(const row of result.rows)validate(row,67);
  console.log("E1052_SUPPORT45_RESIDUAL_UPPER",result.rStrictUpper,"all short rows",result.rows.length);
}
if(require.main===module)prove65();
module.exports={validate,prove65};
