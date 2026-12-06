"use strict";
const {certify}=require("./four-block-certificate");
const natural=require("../natural-normalized-21-169.json");
function verifyPanel(panel) {
  const n=panel.order;
  if(!Number.isInteger(n)||n<22||n>69||String(panel.displacementThousandths)!=="20,55")throw Error("domain");
  const k=Math.round(21*n/61),h=Math.floor(n/2),sizes=[k,h-k,n-h-k,k];
  if(String(sizes)!==String(panel.groups))throw Error("partition");
  const per=natural.rows.find(r=>r.order===n).permanent;
  const rows=new Map(panel.records.map(r=>[r.a+","+r.b,r]));
  if(rows.size!==panel.records.length)throw Error("duplicate");
  let least=null,count=0;
  for(let a=1;a<n;a++)for(let b=a+1;b<n;b++){
    const distance=2*(b-a)**2;
    if(1000*distance<20*n*n||1000*distance>55*n*n)continue;
    const key=a+","+b,row=rows.get(key);if(!row)throw Error("missing "+key);
    const f=Array.from({length:n},(_,i)=>i);[f[a],f[b]]=[f[b],f[a]];
    const check=certify(f,row.weights,sizes,per);
    if(check.status!=="strict"||BigInt(check.lowerBillionths)<=1000000000n)throw Error("failed cut");
    for(const s of Object.keys(check))if(check[s]!==row[s])throw Error("mismatch "+s);
    const lower=BigInt(check.lowerBillionths);if(least===null||lower<least)least=lower;
    rows.delete(key);count++;
  }
  if(rows.size||count!==panel.tested||count!==panel.strict)throw Error("coverage");
  return {n,tested:count,least:String(least)};
}
module.exports={verifyPanel};
if(require.main===module){
  const index=require("./panels/index.json");
  if(index.orders.length!==48)throw Error("order count");
  let tested=0,min=null;
  for(let n=22;n<=69;n++){
    const row=index.orders[n-22];const out=verifyPanel(require("./panels/"+n+".json"));
    if(out.n!==n||row.n!==n||out.tested!==row.tested||out.least!==row.least)throw Error("index "+n);
    tested+=out.tested;let lower=BigInt(out.least);if(min===null||min>lower)min=lower;
  }
  if(tested!==index.total||String(min)!==index.least)throw Error("summary");
  console.log(JSON.stringify({orders:[22,69],tested,least:String(min),originalRootVerdict:null}));
}
