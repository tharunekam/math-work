"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs"), path = require("node:path");
const {rows, g75, raiseBand, immediateBand} = require("./replay.cjs");
const {firstAtCap, sparseOrbit, scalar, quadratic, gcd, named, universe}
  = require("./exclude-large-residual.cjs");
const previous = JSON.parse(fs.readFileSync(path.join(__dirname,"saturated-r71.json"),"utf8"));
function namedFromTips(available,bit){available=available.map(BigInt).sort((a,b)=>a<b?-1:1);const low=(1n<<BigInt(bit))-1n,high=2n*low+1n,marks=[13313n,39937n,1238926361552897n],oddLimit=(high+1n)/2n,gen=[];function walk(i,h){if(i===marks.length){gen.push(h);return}for(let x=h;x<=oddLimit;x*=marks[i])walk(i+1,x)}walk(0,1n);const ps=[];for(let d=2;d<=500;d++)if(ps.every(p=>BigInt(d)%p))ps.push(BigInt(d));function pow(a,e,n){let r=1n;while(e){if(e&1n)r=r*a%n;a=a*a%n;e>>=1n}return r}function may(q){for(const p of ps)if(!(q%p))return q===p;let d=q-1n,k=0;while(!(d&1n)){k++;d>>=1n}for(const a of [2n,3n,5n,7n,11n,13n]){let v=pow(a,d,q);if(v===1n||v===q-1n)continue;let okay=false;for(let j=1;j<k;j++){v=v*v%q;if(v===q-1n){okay=true;break}}if(!okay)return false}return true}let candidates=[],tests=0;function subsets(start,z,names){for(const m of gen){const u=m*z;if(u>oddLimit)continue;let w=2n*u;while(w-1n<low)w*=2n;for(;w-1n<high;w*=2n){const q=w-1n;if(q%3n!==1n)continue;tests++;if(may(q))candidates.push({q:String(q),tips:names.map(String),marks:String(m)})}}for(let j=start;j<available.length;j++){const h=z*available[j];if(h>oddLimit)break;subsets(j+1,h,[...names,available[j]])}}subsets(0,1n,[]);candidates.sort((a,b)=>BigInt(a.q)<BigInt(b.q)?-1:1);return {bit,tips:available.map(String),tests,candidates}}

function modPower(a,e,n){let s=1n;while(e){if(e&1n)s=s*a%n;a=a*a%n;e>>=1n}return s;}
function valuation(x){let v=0;while(!(x&1n)){++v;x>>=1n}return v;}
function terminalBudget(low,bits,end,allow,oneChild=false){
  const min=1n<<BigInt(bits-2),r=min+(13313n-min%39936n+39936n)%39936n;
  const cutoff=(1n<<BigInt(end))-1n,huge=(1n<<163n)-1n,H=1n<<400n;
  if(end>bits+5)throw Error("coefficient bound exceeded");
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

function inspectRow(low,bits,tips){
  const values=[3n,5n,7n,19n,31n,223n,607n,...low.map(BigInt)];
  const bitLength=values.reduce((x,y)=>x*y,1n).toString(2).length;
  const v=values.reduce((s,x)=>s+valuation(x+1n),0);
  const compulsory=3329-989-v-bitLength;
  const signs=new Set([1n,63n]);
  for(const q of tips)for(const x of [...signs])signs.add(x*BigInt(q)%64n);
  const allow=k=>[...signs].some(x=>x*(k-1n)%64n===1n);
  const free=()=>true,checks=[];
  let end=bits;
  for(;;){
    if(++end>bits+5)throw Error("unresolved row length "+low.length);
    if(low.length===20){
      assert(compulsory>=6 && bitLength<4000);
      const c=terminalBudget(low,bits,end,allow);
      checks.push({terminal:c});
      if(!c.possible)break;
    }else{
      assert.equal(low.length,19);
      const noNamed=terminalBudget(low,bits,end,free,true);
      const oneNamed=terminalBudget([...low,String((1n<<BigInt(bits))-1n)],bits,end,free);
      checks.push({noNamed,oneNamed});
      if(!noNamed.possible && !oneNamed.possible)break;
    }
  }
  const first=[],second=[];
  for(let b=bits;b<end;b++){
    for(const q of namedFromTips(tips,b).candidates)first.push({bits:b,...q});
  }
  if(low.length===19){
    for(const q of first){
      const available=[...tips.filter(p=>!q.tips.includes(p)),q.q];
      for(let b=q.bits;b<end;b++)for(const u of namedFromTips(available,b).candidates){
        if(BigInt(u.q)>BigInt(q.q))second.push({after:q.q,bits:b,...u});
      }
    }
  }
  return {low,tips,bitLength,v,compulsory,signed:[...signs].map(Number).sort((a,b)=>a-b),end,checks,first,second};
}

function derive(bits=72){
  const heights=[66,69,75,75,75,75,75,163],floor=1n<<BigInt(bits-2);
  const short=rows.filter(z=>z.low.length<21);
  const pre=firstAtCap(g75,short,69,bits,heights,floor,350000,21);
  const small=raiseBand(g75,short,69,bits,heights,floor,350000,20);
  assert([...pre,...small].every(z=>!z.aborted));
  const prefixes=new Map();
  for(const row of rows)if(row.low.length>=21){const p=row.low.slice(0,21);prefixes.set(p.join(","),p);}
  for(const z of pre)for(const w of z.witnesses){const p=[...short[z.input].low,...w];assert.equal(p.length,21);prefixes.set(p.join(","),p);}
  const labels=new Set([...prefixes.values()].flat()),prefixLabels=labels.size,shortRows=[];
  for(const z of small)for(const w of z.witnesses){
    const low=[...short[z.input].low,...w];
    const caseRow=inspectRow(low,bits,immediateBand(low,g75,bits).tips);
    shortRows.push(caseRow);
    for(const s of low)labels.add(s);
    for(const h of [...caseRow.first,...caseRow.second])labels.add(h.q);
  }
  const previousNames=[...universe,...previous.extra],known=new Set([...previousNames,...named]);
  const extra=[...labels].filter(s=>!known.has(s)).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  const e=extra.reduce((s,z)=>s*BigInt(z),1n)**16n;
  const fixed=previous.fixed.map(z=>{
    const n=(BigInt(z.base)**64n+1n)/2n,u=scalar(BigInt(z.trace),e,n);
    assert(BigInt(extra[0])**16n>n+1n);
    assert.equal(u,quadratic(BigInt(z.trace),e,n));assert.equal(gcd(u-2n,n),1n);
    return {base:z.base,trace:String(u)};
  });
  const variable=sparseOrbit(named,[...previousNames,...extra]);
  assert.deepEqual(variable.fixedGcd,["1","1","1"]);
  assert(variable.variables.every(v=>v.small.every(x=>x.larger||x.remainingBits>1)));
  let tested=0;
  for(const [i,layer] of variable.variables.entries())for(const s of extra){
    const q=BigInt(s),w=valuation(q-1n);
    for(let k=[3,8][i];k<w;k++){++tested;assert.notEqual(modPower(BigInt(layer.base),1n<<BigInt(k),q),q-1n);}
  }
  return {bits,rStrictUpper:String(floor),prefixCount:prefixes.size,prefixLabels,totalLabels:labels.size,
    extra,primaryOrderTests:tested,fixed,variable,shortRows};
}
if(require.main===module){
  const result=derive();
  if(process.argv.includes("--emit"))process.stdout.write(JSON.stringify(result)+"\n");
  else{assert.deepEqual(result,JSON.parse(fs.readFileSync(path.join(__dirname,"signed-cofactor-r70.json"),"utf8")));
    console.log("E1052_SIGNED_COFACTOR_RESIDUAL_UPPER",result.rStrictUpper,"rows",result.shortRows.length);}
}
module.exports={derive,inspectRow,namedFromTips,terminalBudget};
