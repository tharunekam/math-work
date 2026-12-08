"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {continuations}=require("../rank-six-34-continuations/replay.cjs");
const source=fs.readFileSync(path.join(__dirname,"../wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0];
const model=Function(source.replace("const rFloor=1n<<48n","const rFloor=1n<<51n")+"\nreturn makeWideTail")()({rank:6,minRRoot:2**56});
const input=require("./level2-32/range-0000.json").rows.find(z=>z.forms&&z.forms.length);
let a=4194304n,b=4196191n;for(const q of input.row){a*=BigInt(q)+1n;b*=BigInt(q);}
const anchor=1n<<102n,result=[];
for(const z of input.forms){
 const j=BigInt(z.j),lo=BigInt(z.firstK),hi=BigInt(z.lastK),q0=(39936n*lo+13313n)*j-1n,aq=a*(q0+1n)*(anchor+1n)**7n,bq=b*q0*anchor**7n,def=(bq-aq)*10n**26n/bq;
 const out={j:z.j,firstQ:String(q0),lower:String(def),origin:input.origin,suffix:input.suffix,firstK:z.firstK,lastK:z.lastK};
 for(let k=55;k<=90;k++){const T=(1n<<BigInt(k))-1n,extra=(10n**26n+T-1n)/T+(10n**26n+T-2n)/(T-1n),upper=model.bound(input.row,T).upper+extra;if(upper<def){out.cutPower=k;out.combinedUpper=String(upper);break;}}
 const T=2n**BigInt(out.cutPower)-1n,c=continuations([input.row],model,{start:0,end:1,forced:[{i:0,cutPower:out.cutPower}]}).records[0];
 out.named=[];out.rBased=[];out.descendants=[];
 for(const q of c.named){const end=(BigInt(q)/j-13313n)/39936n,u=end<hi?end:hi;if(lo<=u)out.named.push({q35:q,firstK:String(lo),lastK:String(u)});}
 for(const v of c.forms){const j2=BigInt(v.j),start=BigInt(v.firstK),end=BigInt(v.lastK),l=lo>start?lo:start,u=hi<end?hi:end;if(j2>j&&l<=u)out.rBased.push({j2:v.j,firstK:String(l),lastK:String(u)});}
 for(const d of [2n,8n,32n]){const h=((T+1n)/d+1n)/j,end=(h-13313n)/39936n,u=hi<end?hi:end;if(lo<=u)out.descendants.push({d:String(d),firstK:String(lo),lastK:String(u)});}
 result.push(out);
}
assert.deepEqual(result,require("./early-symbolic-size35.json"));
console.log(result.map(z=>[z.j,z.cutPower,z.named.length,z.rBased.length,z.descendants.length]));
