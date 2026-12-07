"use strict";
function restricted(raw,pre,L){
 if(!Array.isArray(pre)||!pre.length||pre.length>=47||new Set(pre).size!==pre.length||pre.some(j=>!Number.isSafeInteger(j)||j<1||j>46))throw Error("assignment prefix");
 const key="kernel/inputs/prior/graph-sources-and-inputs.json",items=JSON.parse(raw[key]),entry=Object.keys(items).find(k=>k.endsWith("/standard-enumeration.js")),needle="const to=y.edges[e+1],j=y.edges[e+2],cost=y.table[j],q=y.B[to];";
 if(!entry||items[entry].split(needle).length!==2)throw Error("stock DFS mismatch");
 items[entry]=items[entry].replace(needle,needle+"if(y.i<="+pre.length+"&&j!=="+JSON.stringify(pre)+"[y.i-1])continue;");
 return {...raw,[key]:JSON.stringify(items)};
}
function prices(s,ids){if(ids===null)return s; if(!Array.isArray(ids)||new Set(ids).size!==ids.length||ids.some(i=>!Number.isSafeInteger(i)||i<0||i>=s.cuts.length))throw Error("assignment interval IDs");return {...s,cuts:ids.map(i=>s.cuts[i])};}
module.exports={restricted,prices};