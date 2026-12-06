const fs=require("node:fs");
for(const [name,k] of [["lattice-raw-price","capacity"],["lattice-joint-price","joint"]]){
 let s=fs.readFileSync(name+".js","utf8"),i=s.indexOf("const best=breaks.map");
 if(i<0||!s.includes("const dmax=")&&!s.includes("let dmax="))throw Error("missing energy-domain code "+name);
 s=s.slice(0,i)+"return {a,w2,w3};}\nmodule.exports={pricesForVariance};";
 fs.writeFileSync("energy-costs-"+k+".js",s);
}
