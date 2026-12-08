"use strict";
function extendKnown(meta,model,candidates,tighten){
 const by={rows:[],excluded:0,unresolved:[],newNumeric:0,symbolic:0},T=1n<<102n;
 for(const input of meta){const row=input.row.map(BigInt),start=BigInt(input.minimum),boundRows=[row];let a=4194304n,b=4196191n;for(const q of row){a*=q+1n;b*=q}
  if(a>=b){by.excluded++;by.rows.push({...input,decision:"overabundant"});continue;}
  a*=(T+1n)**7n;b*=T**7n;if(a>=b){by.unresolved.push(input);by.rows.push({...input,decision:"correction exceeds shortfall"});continue}
  const limit=(b-a)*10n**26n/b,atStart=model.bound(row,start).upper;
  if(atStart<limit){by.excluded++;by.rows.push({...input,decision:"ordered cutoff",upper:String(atStart),lower:String(limit)});continue}
  let cp=51;while((1n<<BigInt(cp))-1n<start)cp++;
  let upper,found=false;for(;cp<=82;cp++){upper=model.bound(row,(1n<<BigInt(cp))-1n).upper;if(upper<limit){found=true;break}}
  if(!found||cp>68){by.unresolved.push(input);by.rows.push({...input,decision:"large range",firstSuccessfulCutPower:found?cp:null});continue}
  const bnd={start:0,end:1,forced:[{i:0,cutPower:cp,lower:String(limit),upper:String(upper)}]},raw=candidates(boundRows,model,bnd);
  raw.records[0].named=raw.records[0].named.filter(q=>BigInt(q)>=start);
  const res=tighten(boundRows,model,bnd,raw).records[0];
  for(const z of res.forms){const j=BigInt(z.j),need=(start+1n+j-1n)/j;
   const k=(need>13313n)?(need-13313n+39935n)/39936n:0n;
   if(k>BigInt(z.firstK))z.firstK=String(k);}
  res.forms=res.forms.filter(z=>BigInt(z.firstK)<=BigInt(z.lastK));
  if(!res.named.length&&!res.forms.length)by.excluded++;by.newNumeric+=res.named.length;if(res.forms.length)by.symbolic++;
  by.rows.push({...input,decision:"complete cutoff",cutPower:cp,cut:res.cut,lower:res.lower,upper:res.upper,named:res.named,forms:res.forms});
 }return by;
}
module.exports={extendKnown};
