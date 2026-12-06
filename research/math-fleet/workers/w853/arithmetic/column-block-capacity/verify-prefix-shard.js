"use strict";
const {makeTangent}=require("./tangent");
const {naturalCut}=require("./natural-cut");
const natural=require("../natural-normalized-21-169.json");
const occupancies=require("../natural-occupancy-21-36.json");
function verifyShard(packet,options={}){
 const {n,first,groups}=packet;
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
   if(!prefix.length||prefix[0]!==first)throw Error("wrong first band");
   let node=root;for(let i=0;i<prefix.length;i++){
     const d=prefix[i];if(!Number.isInteger(d)||d<=0||d>=n||f[d]||node.leaf)throw Error("overlap");
     f[d]=i+1;node=node[d]||(node[d]={});
   }
   if(node.leaf||Object.keys(node).length)throw Error("non-disjoint leaves");
   node.leaf=true;const count=fac[n-1-prefix.length];leaves++;
   if(unresolved){open+=count;return;}
   if(c.natural){
     if(!occ||naturalCut(f,occ)!==c.natural)throw Error("natural plane");
     if(c.natural==="identity minimum"){equal++;strict+=count-1n;}else strict+=count;
   }else if(c.exact){
     if(!options.exact||!options.exact(f,c.exact,row))throw Error("unverified full permutation");
     strict+=count;
   }else{
     if(!Number.isInteger(c.index)||!planes[c.index])throw Error("unknown plane");
     const t=planes[c.index],v=t.lower(f);if(v<=0n)throw Error("nonpositive proof");
     const lower=v*1000000000000n/t.scale;if(min===null||lower<min)min=lower;strict+=count;
   }
 }
 for(const c of packet.cuts)proof(c,false);
 for(const prefix of packet.open)proof({prefix},true);
 if(strict+equal+open!==fac[n-2]||equal>1n||equal>0n&&first!==1)throw Error("coverage");
 return {n,first,leaves,strict:String(strict),identity:String(equal),open:String(open),references:planes.length,leastBlockLogLowerTrillionths:min===null?null:String(min)};
}
module.exports={verifyShard};
if(require.main===module){
 const fs=require("node:fs"),packet=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 console.log(JSON.stringify(verifyShard(packet),null,2));
}
