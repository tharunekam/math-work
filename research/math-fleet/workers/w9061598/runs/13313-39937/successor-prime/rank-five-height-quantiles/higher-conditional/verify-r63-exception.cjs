"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const crypto=require("node:crypto");
const {zeroAfterFirst,exceptionalOne}=require("./r63-exception.cjs");
const {confirmedFront,pairedCases,freeCharge}=require("./verify-lower.cjs");
const {universe}=require("./exclude-large-residual.cjs");
const {cohort}=require("./frontier-three.cjs");
const {terminalWithFivePrimaries}=require("./terminal-five-primaries.cjs");
const {charges,terminalBudget}=require("./two-spare-rows.cjs");
const {boundedTipValuations}=require("./tip-valuations.cjs");
const {binarySource}=require("./binary-semiprime.cjs");
const {binaryAffine}=require("./binary-affine.cjs");
const read=file=>JSON.parse(fs.readFileSync(path.join(__dirname,file),"utf8"));
function check(front,bits,alphabet){
  const interval=bits-2,end=bits+7,paired=[],binary=[];
  const next=(tips,q)=>[...tips.filter(x=>!q.tips.includes(x)),q.q];
  const bin=(i,key,low,tips,d=null)=>binary.push({i,key,low,tips,d});
  function add(i,key,low,tips,single){
    paired.push({i,key,low,tips,single});
    if(single)for(const d of [null,4,16,64,256])bin(i,key+"-d"+String(d??0),low,tips,d);
  }
  for(const r of front.rows){
    if(r.twoSpare)add(r.i,"row",r.low,r.tips,r.singlePossible);
    if(r.threeSpare)paired.push({i:r.i,key:"three",low:r.low,tips:r.tips,three:true});
    if(r.binary)bin(r.i,"complete",r.low,r.tips);
    for(const q of r.first){
      const l=[...r.low,q.q],t=next(r.tips,q);
      if(q.binary)bin(r.i,"first-"+q.q,l,t);
      if(q.twoSpare)add(r.i,"first-"+q.q,l,t,q.singlePossible);
      for(const u of q.descendants)if(u.binary)bin(r.i,"second-"+q.q+"-"+u.q,[...l,u.q],next(t,u));
    }
  }
  for(const {i,key,low,tips,single,three} of paired){
    const valuation=boundedTipValuations(tips),m=valuation.map(x=>x.max),B=3329-989-charges(low).v;
    const result=pairedCases(tips,bits),W=freeCharge(low,tips);
    assert(valuation.every(v=>v.zeros===0));
    assert(W>438+490 && W-490>=128 && W-end-8>=1024);
    assert.deepEqual({i,key,tips,result,valuation},read("paired-r"+interval+"-"+i+"-"+key+".json"));
    if(single){
      if(i===133&&key==="first-54795854917455054847")zeroAfterFirst(low,tips,alphabet);
      else assert(!terminalWithFivePrimaries(low,bits,end,()=>false).possible);
      assert(B-8-127-Math.max(...m)>1523 && B-8-Math.max(...m)-1523>=128 && B-8-m[0]-m[1]>1523);
    }
    if(three){
      if(i===133)exceptionalOne(low);
      else assert(!terminalBudget(low,bits,end,d=>d===4n).possible);
      // Two free small vertices and the distinguished large spare.
      assert(B-16-254>1523);
      // One free small vertex, one assigned secondary, two separate anomalies.
      assert(B-16-127-Math.max(...m)>1523);
      assert(B-16-127-1523>=128);
      // Two assigned secondaries, the C anomaly and two donor anomalies.
      assert(B-16-m[0]-m[1]>1523);
      assert(B-16-1523-Math.max(...m)>=128);
      assert(B-16-1523>2*127);
      const roots=[4,16,64,256],shapes=[[],...roots.map(a=>[[a,1]]),
        ...roots.flatMap((a,j)=>roots.slice(j+1).map(b=>[[a,1],[b,1]]))];
      for(const a of roots)for(let n=2;a*n<512;n*=4)shapes.push([[a*n,n+1]]);
      const evidence=shapes.map(p=>binaryAffine(tips,p,interval,interval+1,0,16));
      assert(evidence.every(r=>!r.kept.length));
      for(let j=0;j<evidence.length;j+=4){
        const last=Math.min(j+3,evidence.length-1);
        assert.deepEqual(evidence.slice(j,last+1),read("three-spare-r"+interval+"-"+i+"-"+j+"-"+last+".json"));
      }
    }
  }
  for(const i of [...new Set(binary.map(x=>x.i))]){
    const data=binary.filter(x=>x.i===i).map(({key,low,tips,d})=>{
      const valuation=boundedTipValuations(tips),B=3329-989-charges(low).v;
      assert(valuation.every(v=>v.zeros===0));
      assert(B-valuation[0].max-valuation[1].max>1523);
      const result=binarySource(tips,d,interval,interval+1,0,16);
      assert(!result.kept.length);
      return {key,d,tips,valuation,result};
    });
    assert.deepEqual(data,read("binary-r"+interval+"-row-"+i+".json"));
  }
}
if(require.main===module){
 const earlier=["saturated-r71.json","signed-cofactor-r70.json","semiprime-r69.json","two-spare-r68.json","binary-rows-r67.json","lower-r66.json","lower-r65.json","lower-r64.json"].map(read);
 const names=[...universe,...earlier.flatMap(q=>(q.separation??q).extra)];
 const result=cohort(confirmedFront(65),65,names,earlier.at(-1).separation.fixed);
 const archived=read("lower-r63-index.json"),rows=[];
 for(const part of archived.parts){
   assert.equal(part.first,rows.length);
   const bytes=fs.readFileSync(path.join(__dirname,part.name));
   assert.equal(crypto.createHash("sha256").update(bytes).digest("hex"),part.sha256);
   const block=JSON.parse(bytes);assert.equal(block.length,part.count);rows.push(...block);
 }
 const {parts,...index}=archived;assert.deepEqual(result,{...index,rows});
 check(result,65,new Set([...names,...result.separation.extra]));
 console.log("E1052_SUPPORT45_RESIDUAL_UPPER", "14208658128156064770", "sole residual-dependent vertex below T72 if r >= 2^63", "4r-1", "short rows",result.rows.length);
}
module.exports={check};
