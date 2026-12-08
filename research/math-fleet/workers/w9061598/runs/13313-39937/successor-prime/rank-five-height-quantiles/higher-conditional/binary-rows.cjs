"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {rows,g75,raiseBand,immediateBand}=require("./replay.cjs");
const {firstAtCap,sparseOrbit,scalar,quadratic,gcd,named,universe}=require("./exclude-large-residual.cjs");
const {namedFromTips}=require("./signed-cofactors.cjs");
const {analyseFixed,variableResidues,smooth}=require("./semiprime.cjs");
const {fixedPolynomial,variablePolynomial}=require("./two-affine.cjs");
const {binarySource}=require("./binary-semiprime.cjs");
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
const r71=read("saturated-r71.json"),r70=read("signed-cofactor-r70.json"),
  r69=read("semiprime-r69.json"),r68=read("two-spare-r68.json");
function terminalBudget(low,bits,end,allow,oneChild=false){
  const min=1n<<BigInt(bits-2),r=min+(13313n-min%39936n+39936n)%39936n;
  const cutoff=(1n<<BigInt(end))-1n,huge=(1n<<163n)-1n,H=1n<<400n;
  if(end>bits+7)throw Error("coefficient bound exceeded");
  let n=4194304n,den=4196191n;
  for(const q of low.map(BigInt)){n*=q+1n;den*=q;}
  const roots=[];
  for(let k=4n;k*r-1n<cutoff;k*=4n)if(allow(k))roots.push(k*r-1n);
  if(oneChild && 8n*r-3n<cutoff)roots.push(8n*r-3n);
  const other=32-low.length-1-roots.length;
  n*=(H+1n)**5n*(r*r+1n)*(huge+1n)*(cutoff+1n)**BigInt(other);
  den*=H**5n*r*r*huge*cutoff**BigInt(other);
  for(const q of roots){n*=q+1n;den*=q;}
  return {possible:n>=den,roots:roots.map(String)};
}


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
      const stages=actualStages(low,tips,bits,bits+7,bits-1);
      row.stages=stages;row.end=stages.end;
      if(!row.end)throw Error("twenty retained");
      for(let e=bits;e<row.end;e++)for(const q of namedFromTips(tips,e).candidates){
        row.first.push({e,...q});labels.add(q.q);
      }
    }else{
      assert.equal(low.length,19);
      const e=bits+7;const plain=terminalBudget(low,bits,e,()=>true,true);row.end=e;row.noName=plain;row.twoSpare=plain.possible;
      for(let v=bits;v<e;v++)for(const q of namedFromTips(tips,v).candidates){
        labels.add(q.q);
        const available=[...tips.filter(p=>!q.tips.includes(p)),q.q];
        const withName=[...low,q.q];
        let stages=null;
        if(terminalBudget(withName,bits,cap,()=>true).possible){
          stages=actualStages(withName,available,bits,e,bits-1);
          if(!stages.end){if(!["633384854939009810431","876840714899629801471"].includes(q.q))throw Error("unrecognized binary row "+q.q);stages.binary=true;}
        }
        row.first.push({e:v,...q,stages});
        for(let b=v;b<e;b++)for(const s of namedFromTips(available,b).candidates){
          if(BigInt(s.q)>BigInt(q.q)){labels.add(s.q);row.second.push({after:q.q,e:b,...s});}
        }
      }
    }
    shortRows.push(row);
  }
  const previousNames=[...universe,...r71.extra,...r70.extra,...r69.separation.extra,...r68.separation.extra];
  return {bits,rStrictUpper:String(floor),prefixCount:prefixes.size,prefixLabels,totalLabels:labels.size,
    shortRows,separation:sparseSep(labels,previousNames,r68.separation.fixed)};
}

function checkExceptional(row){
  const low=1n<<67n,high=(1n<<68n)-1n,roots=[4,16,64,256],all=[];
  const L=row.tips.reduce((v,s)=>v*BigInt(s),1n).toString(2).length;
  const v=charges(row.low).v;
  assert.equal(v,227);assert.equal(L,313);
  assert(3329-989-v-L>1523+128);
  assert(989+v+L+8+1523<3329);
  assert(3329-989-v-L-76-8>1523);
  assert(!terminalBudget(row.low,69,76,()=>false).possible);
  const ranges=[[0,2],[2,5],[5,9],[9,16]];
  for(const [a,b]of ranges){const x=binarySource(row.tips,null,67,68,a,b);
    assert.equal(x.kept.length,0);assert.deepEqual(x,read("binary-r67-p"+String(a).padStart(2,"0")+".json"));}
  const options=roots.map(d=>binarySource(row.tips,d,67,68,0,16));
  assert(options.every(x=>x.mask512===0));assert.deepEqual(options,read("binary-r67-optional.json"));
  const support=[];
  for(const u of [null,...roots]){
    for(const d of roots)if(d!==u)support.push({u,slope:d,offset:1,variable:!!u});
    if(u)for(let e=2;u*e<512;e*=4)support.push({u,slope:u*e,offset:e+1,variable:false});
  }
  const smooths={};for(const b of [13313,39937])smooths[b]=smooth(((BigInt(b)**64n+1n)/2n)/(3n*(4n*low-1n)));
  for(const x of support){const {u,slope,offset,variable}=x,fx=[],vv=[];
    for(const b of [13313,39937])for(const wh of variable?["none","first","second"]:["none"])
      fx.push(fixedPolynomial(row.tips,slope,offset,u,wh,low,high,b,smooths[b]));
    for(const use of variable?[false,true]:[false])
      vv.push(...variablePolynomial(row.tips,slope,offset,u,use,low,high));
    assert([...fx,...vv].every(z=>z.kept.length===0));all.push({...x,fx,vv});
  }
  assert.deepEqual({floor:String(low),max:String(high),cut:76,cases:all},read("two-affine-r67.json"));
}
function checkAugmented(row,h){
  const tips=[...row.tips.filter(q=>!h.tips.includes(q)),h.q],c=charges([...row.low,h.q]);
  const B=tips.reduce((p,z)=>p*BigInt(z),1n).toString(2).length;
  assert(3329-989-c.v-B>1523);
  const u=binarySource(tips,null,67,68,0,16);assert.equal(u.kept.length,0);
  assert.deepEqual(u,read("binary-r67-extra-"+h.q+".json"));
}
if(require.main===module){
  const result=derive(69),special=result.shortRows.filter(z=>z.twoSpare);assert.equal(special.length,1);
  checkExceptional(special[0]);
  let restored=0;for(const row of result.shortRows)for(const h of row.first)if(h.stages?.binary){++restored;checkAugmented(row,h);}
  assert.equal(restored,2);assert.deepEqual(result,read("binary-rows-r67.json"));
  console.log("E1052_BINARY_RESIDUAL_UPPER",result.rStrictUpper,"profiles",result.shortRows.length);
}
module.exports={derive,checkExceptional,checkAugmented};
