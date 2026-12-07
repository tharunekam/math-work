const fs=require("node:fs"),path=require("node:path"),{words,parseDirections,lift130}=require("./lift.js"),{restore169}=require("./fast-final.js"),{directReplay169}=require("./direct-final.js");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");const manifest=JSON.parse(read("manifest.json"));const expected=JSON.parse(read("summary.json"));const cache={};
function run(label){let totalParents=0,admitted=0;
 for(const M of manifest){const input=JSON.parse(read(M.name));
 if(label==="regenerate"){const tag=M.ordinary+"/"+M.holes;if(!cache[tag]){const fname=M.ordinary===98?"E98-H4.txt":M.ordinary===99?"E99-H5.txt":"E100-H5.txt";const p=words(read(fname));cache[tag]={p,d:parseDirections(M.ordinary,M.holes,p,M.ordinary===99?read("E99-rows.tsv"):null)};}
 const {p,d}=cache[tag];const r=lift130(p,d,M.holes,M.start,M.stop);if(JSON.stringify(r)!==JSON.stringify(input))throw Error("parent mismatch "+M.name);}
 const stats={};for(const sys of input.out){const z=label==="direct"?directReplay169(sys):restore169(sys).stats;for(const[k,v]of Object.entries(z))stats[k]=(stats[k]||0)+v;}
 const a=label==="direct"?stats.accepted:stats.complete;
 if((a||0)!==0||(label==="direct"?(stats.repairs||0):(stats.repairNonfork||0))!==(M.final.repairNonfork||0))throw Error("terminal mismatch "+M.name);
 totalParents+=input.out.length;admitted+=a||0;
 }
 if(totalParents!==1928||admitted!==0)throw Error("incorrect frontier");return {mode:label,totalParents,admitted};
}
console.log(JSON.stringify(run(process.argv[2]||"fast"),null,2));
