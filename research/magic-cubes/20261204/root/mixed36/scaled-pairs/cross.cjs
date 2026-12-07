const {buildPools,buildGroups,specialGroups,literatureGroups,dihedralStrips,alignPools}=require("./search.cjs");

function crossRun(mode,quarter){
 const small=()=>buildPools(250,7,3).pools;
 const lit=()=>buildGroups(literatureGroups(),7,3,true).pools;
 function special(){const ss=dihedralStrips(24,21,10n**15n).seeds;return buildGroups(specialGroups(ss.slice(quarter*1050,(quarter+1)*1050)),6,3).pools;}
 const indexed=mode==="small-published"?small():mode==="special-published"?lit():small(),queried=mode==="small-published"?lit():special();
 for(const p of indexed)p.indexed=true;for(const p of queried)p.indexed=false;
 const groups=indexed.concat(queried),receipts=[];for(let j=0;j<12;j++)receipts.push(alignPools(groups,j,12,true));return {mode,quarter,indexed_pools:indexed.length,query_pools:queried.length,receipts};
}
const [mode,quarter="0"]=process.argv.slice(2);if(!["small-published","special-published","small-special"].includes(mode)||!Number.isInteger(+quarter)||+quarter<0||+quarter>3)throw Error("bad parameters");console.log(JSON.stringify(crossRun(mode,+quarter),null,2));