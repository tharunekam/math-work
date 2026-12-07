"use strict";
const {makeTangent}=require("./tangent");
const {anchorCut}=require("./anchor-cut");
const {naturalCut}=require("./natural-cut");
const natural=require("../natural-normalized-21-169.json");
const occupancies=require("../natural-occupancy-21-36.json");
const {makePermanent}=require("./half-permanent");
const {makeColexLower}=require("./colex-lower");
const {exact:twoEndedPermanent}=require("./two-ended-permanent");
function verifyShard(packet,options={}){
 let positiveOracle=null,compactOracle=null;
 const {n,first,groups}=packet;
 const fixed=packet.fixedPrefix||[first];
 if(fixed[0]!==first||fixed.length>n-1||new Set(fixed).size!==fixed.length||fixed.some(x=>!Number.isInteger(x)||x<1||x>=n))throw Error("invalid fixed prefix");
 if(!Number.isInteger(n)||n<4||n>69||!Number.isInteger(first)||first<1||first>=n)throw Error("shard");
 const row=natural.rows.find(r=>r.order===n),occ=occupancies.find(r=>r.n===n);
 if(!row||occ&&occ.naturalPermanent!==row.permanent)throw Error("natural reference");
 const planes=packet.profiles.map(({profile,weights})=>{
   if(profile.length!==n)throw Error("profile size");
   const t=makeTangent(profile,groups,row.permanent,weights);
   if(!t)throw Error("invalid plane");return t;
 });
 const root={},fac=[1n];for(let i=1;i<n;i++)fac[i]=fac[i-1]*BigInt(i);
 let strict=0n,equal=0n,open=0n,leaves=0,min=null;
 function proof(c,unresolved){
   const f=Array(n).fill(0),prefix=c.prefix;
   if(prefix.length<fixed.length||fixed.some((v,i)=>v!==prefix[i]))throw Error("wrong first band");
   let node=root;for(let i=0;i<prefix.length;i++){
     const d=prefix[i];if(!Number.isInteger(d)||d<=0||d>=n||f[d]||node.leaf)throw Error("overlap");
     f[d]=i+1;node=node[d]||(node[d]={});
   }
   if(node.leaf||Object.keys(node).length)throw Error("non-disjoint leaves");
   node.leaf=true;const count=fac[n-1-prefix.length];leaves++;
   if(unresolved){open+=count;return;}
   if(c.energy){
     if(packet.analyticEnergy!=="reflection-scale-panel"||!require("./prefix-minimum-energy").certified(f,require("../../research-notes/asymptotic/reflection-scale-panel.json")))throw Error("unverified energy leaf");
     strict+=count;
   }else if(c.natural){
     if(!occ||naturalCut(f,occ)!==c.natural)throw Error("natural plane");
     if(c.natural==="identity minimum"){equal++;strict+=count-1n;}else strict+=count;
   }else if(c.anchor){
     if(anchorCut(f,row.permanent)!==c.anchor)throw Error("unverified cofactor anchor");strict+=count;
   }else if(c.compactLower){
     if(n!==26||f.slice(1).some(x=>x===0))throw Error("invalid compact lower-bound leaf");
     if(!compactOracle)compactOracle=makeColexLower(n,32);
     const value=compactOracle(f);
     if(String(value)!==c.compactLower||value<=BigInt(row.permanent))throw Error("unverified compact lower bound");
     strict+=count;
   }else if(c.certifiedLower){
     if(f.slice(1).some(x=>x===0))throw Error("incomplete lower-bound leaf");
     const value=makeColexLower(n)(f);if(String(value)!==c.certifiedLower||value<=BigInt(row.permanent))throw Error("unverified lower-bound leaf");
     strict+=count;
   }else if(c.exact){
     if(f.slice(1).some(x=>x===0))throw Error("incomplete exact leaf");
     if(!positiveOracle)positiveOracle=n>24?f=>BigInt(twoEndedPermanent(n,f).permanent):makePermanent(n);
     const value=positiveOracle(f);if(String(value)!==c.exact||value<=BigInt(row.permanent))throw Error("unverified full permutation");
     strict+=count;
   }else{
     if(!Number.isInteger(c.index)||!planes[c.index])throw Error("unknown plane");
     const t=planes[c.index],v=t.lower(f);if(v<=0n)throw Error("nonpositive proof");
     const lower=v*1000000000000n/t.scale;if(min===null||lower<min)min=lower;strict+=count;
   }
 }
 for(const c of packet.cuts)proof(c,false);
 for(const prefix of packet.open)proof({prefix},true);
 if(strict+equal+open!==fac[n-1-fixed.length]||equal>1n||equal>0n&&first!==1)throw Error("coverage");
 return {n,first,...(fixed.length>1?{fixedPrefix:fixed}:{}),leaves,strict:String(strict),identity:String(equal),open:String(open),references:planes.length,leastBlockLogLowerTrillionths:min===null?null:String(min)};
}
module.exports={verifyShard};
if(require.main===module){
 const fs=require("node:fs"),packet=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 console.log(JSON.stringify(verifyShard(packet),null,2));
}
