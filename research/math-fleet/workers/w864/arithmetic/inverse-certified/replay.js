"use strict";
const {verifyEcpp}=require("../verify-ecpp");
const {check}=require("../verify-norm-search");
const {setup,order,cofactor}=require("../inverse-700/verify");
const base=require("../inverse-200-350.json"),previous=require("../elliptic-prime-certificates/certificates.json");
const factors={...require("../inverse-700/components.json"),...require("../inverse-700-completion/components.json")};
function certify(extraCurves={}){
 const ec={...previous,...require("./curves.json"),...extraCurves};
 const convert=x=>Array.isArray(x)?x.map(convert):BigInt(x);
 const leaf=n=>{if(n<2n||n>=100000000n)return false;for(let p=2n;p*p<=n;p++)if(n%p===0n)return false;return true;};
 let ellipticSteps=0;for(const [n,cert]of Object.entries(ec))ellipticSteps+=verifyEcpp(BigInt(n),convert(cert),leaf).steps;
 const packet=JSON.parse(JSON.stringify(base));Object.assign(packet.certificates,require("./pocklington-and-norm.json"));
 for(const row of packet.orders)row.complete=true;
 const prior=check(packet,p=>Object.hasOwn(ec,String(p)));
 const proved=new Set([...Object.keys(ec),...Object.keys(packet.certificates)]),f=setup(factors,proved);
 const archived=require("../inverse-700/arithmetic.json"),additions=require("../inverse-700-completion/additional-orders.json"),byOrder=new Map([...archived.orders,...additions].map(o=>[o.d,o]));
 const orders=[];for(let d=1;d<=700;d++){const ff=f(d);if(ff){const out=order(d,ff);if(JSON.stringify(out)!==JSON.stringify(byOrder.get(d))||out.hits.some(z=>z.passes&&!z.prime))throw Error("order "+d);orders.push(d);}}
 const cf=[];for(let t=2;t<=701;t++){const out=cofactor(t,f);if(!out.complete||out.hits?.some(z=>z.passes)||JSON.stringify(out)!==JSON.stringify(archived.cofactors[t-2]))throw Error("cofactor "+t);cf.push(t);}
 let initial=0;while(orders.includes(initial+1))initial++;
 return {prior,ellipticRoots:Object.keys(ec).length,ellipticSteps,nonellipticRoots:Object.keys(packet.certificates).length,certifiedOrders:orders.length,initialOrder:initial,orders,complementaryFactors:[cf[0],cf.at(-1)],compositeHits:0,originalRootVerdict:null};
}
module.exports={certify};if(require.main===module)console.log(JSON.stringify(certify(),null,2));