"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {raiseBand,g75,checkpoints}=require("./replay.cjs");
const {universe}=require("./exclude-large-residual.cjs");
const {charges,terminalBudget}=require("./two-spare-rows.cjs");
const {cohort}=require("./lower-frontier.cjs");
const {smooth}=require("./semiprime.cjs");
const {fixedPolynomial,variablePolynomial}=require("./two-affine.cjs");
const {binarySource}=require("./binary-semiprime.cjs");
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
function confirmedFront(b){
  if(checkpoints[b])return checkpoints[b];
  const from=b>66?66:63,prior=checkpoints[from],heights=[66,69,75,75,75,75,75,163];
  const scanned=raiseBand(g75,prior,from,b,heights,1n<<BigInt(b-2),350000);
  assert(scanned.every(x=>!x.aborted));
  return scanned.flatMap(x=>x.witnesses.map(w=>({src:x.input,low:[...prior[x.input].low,...w]})));
}
function pairedCases(tips,bits){
  const low=1n<<BigInt(bits-2),high=(1n<<BigInt(bits-1))-1n,roots=[4,16,64,256],cases=[];
  const smooths={};for(const base of [13313,39937])smooths[base]=smooth(((BigInt(base)**64n+1n)/2n)/(3n*(4n*low-1n)));
  const shapes=[];
  for(const u of [null,...roots]){
    for(const d of roots)if(d!==u)shapes.push({u,slope:d,offset:1,variable:!!u});
    if(u)for(let m=2;u*m<512;m*=4)shapes.push({u,slope:u*m,offset:m+1,variable:false});
  }
  for(const x of shapes){const {u,slope,offset,variable}=x,fx=[],vv=[];
    for(const base of [13313,39937])for(const wh of variable?["none","first","second"]:["none"])
      fx.push(fixedPolynomial(tips,slope,offset,u,wh,low,high,base,smooths[base]));
    for(const use of variable?[false,true]:[false])vv.push(...variablePolynomial(tips,slope,offset,u,use,low,high));
    assert([...fx,...vv].every(z=>z.kept.length===0));cases.push({...x,fx,vv});
  }
  return cases;
}
function freeCharge(low,tips){return 3329-989-charges(low).v-tips.reduce((s,q)=>s*BigInt(q),1n).toString(2).length;}
function supplemental(row,bits){
  const binary=[];
  if(row.twoSpare){
    const W=freeCharge(row.low,row.tips);
    assert(W>438+490 && W-490>=128 && W-(bits+7)-8>=1024);
    const cases=pairedCases(row.tips,bits),floor=String(1n<<BigInt(bits-2)),max=String((1n<<BigInt(bits-1))-1n);
    assert.deepEqual({index:row.i,floor,max,cut:bits+7,cases},read("two-affine-r"+(bits-2)+"-profile-"+row.i+".json"));
    if(row.singlePossible){
      assert(W>1523+128 && W-8-(bits+7)>1523 && 3329-W+8+1523<3329);
      assert(!terminalBudget(row.low,bits,bits+7,()=>false).possible);
      for(const d of [null,4,16,64,256])binary.push({tag:"base-"+String(d??0),tips:row.tips,d});
    }
  }
  function add(label,low,tips){
    assert(freeCharge(low,tips)>1523);
    binary.push({tag:label,tips,d:null});
  }
  if(row.binary)add("complete",row.low,row.tips);
  for(const q of row.first.filter(z=>z.binary))add(q.q,[...row.low,q.q],[...row.tips.filter(t=>!q.tips.includes(t)),q.q]);
  if(binary.length){
    const out=binary.map(v=>({index:row.i,...v,result:binarySource(v.tips,v.d,bits-2,bits-1,0,16)}));
    assert(out.every(z=>z.result.kept.length===0));assert.deepEqual(out,read("binary-r"+(bits-2)+"-profile-"+row.i+".json"));
  }
}
function prove66(){
  const previous=["saturated-r71.json","signed-cofactor-r70.json","semiprime-r69.json","two-spare-r68.json","binary-rows-r67.json"].map(read);
  const previousNames=[...universe,...previous.flatMap(z=>(z.separation??z).extra)];
  const result=cohort(confirmedFront(68),68,previousNames,previous.at(-1).separation.fixed);
  assert.deepEqual(result,read("lower-r66.json"));
  for(const r of result.rows)supplemental(r,68);
  console.log("E1052_SUPPORT45_RESIDUAL_UPPER",result.rStrictUpper,"all short rows",result.rows.length);
}
if(require.main===module)prove66();
module.exports={confirmedFront,pairedCases,freeCharge,supplemental};
