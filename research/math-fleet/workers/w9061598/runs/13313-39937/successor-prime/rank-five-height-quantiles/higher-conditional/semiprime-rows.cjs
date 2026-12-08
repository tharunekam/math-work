"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {rows,g75,raiseBand,immediateBand}=require("./replay.cjs");
const {firstAtCap,sparseOrbit,scalar,quadratic,gcd,named,universe}=require("./exclude-large-residual.cjs");
const {terminalBudget,namedFromTips}=require("./signed-cofactors.cjs");
const {analyseFixed,variableResidues}=require("./semiprime.cjs");
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
const r71=read("saturated-r71.json"),r70=read("signed-cofactor-r70.json");
function saturatedUpper(low,bits,end,tips,disable=new Set()){
  const signs=new Set([1n,63n]);
  for(const p of tips)for(const x of [...signs])signs.add(x*BigInt(p)%64n);
  return terminalBudget(low,bits,end,d=>!disable.has(Number(d))&&[...signs].some(y=>(d-1n)*y%64n===1n));
}
function charges(low){
  const all=[3n,5n,7n,19n,31n,223n,607n,...low.map(BigInt)];
  let v=0;for(const q of all){let z=q+1n;while(!(z&1n)){v++;z>>=1n;}}
  const B=all.reduce((x,y)=>x*y,1n).toString(2).length;
  return {B,v,threshold:3329-989-v-B};
}
function actualStages(low,tips,bits,maximum,priorLower){
  const charge=charges(low);assert(charge.threshold>=1024&&charge.B<4000);
  const disabled=new Set(),tests=[];
  while(saturatedUpper(low,bits,maximum,tips,disabled).possible){
    const maximumSlope=1<<(maximum-bits+2);
    let selected=null;
    for(let d=4;d<maximumSlope;d*=4)if(!disabled.has(d)){selected=d;break}
    if(selected===null)break;
    const floor=1n<<BigInt(bits-2),ceil=(1n<<BigInt(priorLower))-1n;
    const fixed=[13313,39937].map(base=>analyseFixed(tips,selected,floor,ceil,base));
    const variable=variableResidues(tips,selected,floor,ceil);
    if([...fixed,...variable].some(x=>x.kept.length))throw Error("possible actual secondary");
    disabled.add(selected);tests.push({d:selected,fixed,variable});
  }
  for(let b=bits+1;b<=maximum;b++)if(!saturatedUpper(low,bits,b,tips,disabled).possible){
    return {end:b,charge,tests,disabled:[...disabled]};
  }
  return {end:null,charge,tests,disabled:[...disabled]};
}
function sparseSep(labels,knownNames,previousFixed){
  const known=new Set([...knownNames,...named]);
  const extra=[...labels].filter(x=>!known.has(x)).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  const e=extra.reduce((s,q)=>s*BigInt(q),1n)**16n;
  const fixed=previousFixed.map(z=>{const n=(BigInt(z.base)**64n+1n)/2n;
    assert(BigInt(extra[0])**16n>n+1n);
    const u=scalar(BigInt(z.trace),e,n);assert.equal(u,quadratic(BigInt(z.trace),e,n));
    assert.equal(gcd(u-2n,n),1n);return {base:z.base,trace:String(u)};
  });
  const variable=sparseOrbit(named,[...knownNames,...extra]);
  assert.deepEqual(variable.fixedGcd,["1","1","1"]);
  assert(variable.variables.every(y=>y.small.every(x=>x.larger||x.remainingBits>1)));
  let primaryTests=0;
  for(const [i,z] of variable.variables.entries())for(const s of extra){
    const q=BigInt(s);let h=q-1n,v=0;while(!(h&1n)){h>>=1n;++v;}
    let power=BigInt(z.base)%q;
    for(let k=0;k<v;k++){if(k>=[3,8][i]){primaryTests++;assert.notEqual(power,q-1n);}power=power*power%q;}
  }
  return {extra,fixed,variable,primaryTests};
}
function derive(bits=71){
  const heights=[66,69,75,75,75,75,75,163],floor=1n<<BigInt(bits-2),cap=bits+5;
  const short=rows.filter(z=>z.low.length<21);
  const pre=firstAtCap(g75,short,69,bits,heights,floor,350000,21);
  const small=raiseBand(g75,short,69,bits,heights,floor,350000,20);
  assert([...pre,...small].every(z=>!z.aborted));
  const prefixes=new Map();
  for(const z of rows)if(z.low.length>=21){const v=z.low.slice(0,21);prefixes.set(v.join(","),v);}
  for(const z of pre)for(const w of z.witnesses){const v=[...short[z.input].low,...w];assert.equal(v.length,21);prefixes.set(v.join(","),v);}
  const labels=new Set([...prefixes.values()].flat()),prefixLabels=labels.size,shortRows=[];
  for(const root of small)for(const w of root.witnesses){
    const low=[...short[root.input].low,...w],tips=immediateBand(low,g75,bits).tips;
    low.forEach(s=>labels.add(s));
    const row={low,tips,first:[],second:[]};
    if(low.length===20){
      const stages=actualStages(low,tips,bits,cap,bits-1);
      row.stages=stages;row.end=stages.end;
      if(!row.end)throw Error("twenty retained");
      for(let e=bits;e<row.end;e++)for(const q of namedFromTips(tips,e).candidates){
        row.first.push({e,...q});labels.add(q.q);
      }
    }else{
      assert.equal(low.length,19);
      const e=cap;
      row.end=e;row.noName=terminalBudget(low,bits,e,()=>true,true);
      if(row.noName.possible)throw Error("nineteen unassigned retained");
      for(let v=bits;v<e;v++)for(const q of namedFromTips(tips,v).candidates){
        labels.add(q.q);
        const available=[...tips.filter(p=>!q.tips.includes(p)),q.q];
        const withName=[...low,q.q];
        let stages=null;
        if(terminalBudget(withName,bits,e,()=>true).possible){
          stages=actualStages(withName,available,bits,e,bits-1);
          if(!stages.end)throw Error("nineteen plus one retained");
        }
        row.first.push({e:v,...q,stages});
        for(let b=v;b<e;b++)for(const s of namedFromTips(available,b).candidates){
          if(BigInt(s.q)>BigInt(q.q)){labels.add(s.q);row.second.push({after:q.q,e:b,...s});}
        }
      }
    }
    shortRows.push(row);
  }
  const previousNames=[...universe,...r71.extra,...r70.extra];
  return {bits,rStrictUpper:String(floor),prefixCount:prefixes.size,prefixLabels,totalLabels:labels.size,
    shortRows,separation:sparseSep(labels,previousNames,r70.fixed)};
}

if(require.main===module){
  const result=derive();
  if(process.argv.includes("--emit"))process.stdout.write(JSON.stringify(result)+"\n");
  else{assert.deepEqual(result,read("semiprime-r69.json"));console.log("E1052_SEMIPRIME_RESIDUAL_UPPER",result.rStrictUpper);}
}
module.exports={derive,actualStages,charges,saturatedUpper,sparseSep};
