"use strict";
const fs=require("fs"),path=require("path"),os=require("os"),cp=require("child_process");
const cwd=fs.mkdtempSync(path.join(__dirname,".cutoff58-check-")),dir=path.join(cwd,"research-notes","asymptotic");fs.mkdirSync(dir,{recursive:true});
function copy(src,dst){fs.mkdirSync(path.dirname(dst),{recursive:true});fs.copyFileSync(src,dst);}
for(const name of fs.readdirSync(__dirname))if(name.endsWith(".js")||["inputs-58-60.json","centered-esp-by-degree-21-169.json"].includes(name))copy(path.join(__dirname,name),path.join(dir,name));
for(const p of ["../../arithmetic/natural-normalized-21-169.json","../../arithmetic/exact-cofactor-lags-21-60.json","natural-profile/profile.json"])copy(path.resolve(__dirname,p),path.resolve(dir,p));
function run(file,args=[]){return cp.execFileSync(process.execPath,["--max-old-space-size=360",file,...args.map(String)],{cwd:dir,encoding:"utf8",maxBuffer:8*1024*1024,stdio:["ignore","pipe","pipe"]});}
function check(ok,l){if(!ok)throw Error(l);}
function read(file){return JSON.parse(fs.readFileSync(path.join(dir,file),"utf8"));}
try{
 const opts=process.argv.slice(2);if(opts.length)check(opts.length===1&&[58,59,60].includes(+opts[0]),"optional order must be 58, 59 or 60");
 const orders=opts.length?[+opts[0]]:[58,59,60],pairs=new Set(orders.map(n=>n===60?"60-60":"58-59"));
 for(const pair of pairs){const a=pair.split("-");run("prepare-lower.js",a);run("make-medium.js",a);}
 const rangeKernels=JSON.parse(run("range-kernels.js")),calibration=JSON.parse(run("calibrate-58.js")),staticInfo=run("run-static58.js"),extra=JSON.parse(run("extra-reflection-build.js"));
 const capacity=read("high-capacity-58.json"),reflection=read("high-cut-58.json");check(capacity.staticFrom===".126"&&reflection.interval.join(",")===".054,.126"&&extra.interval.join(",")===".049,.054","static coverage");
 const result=[];
 for(const n of orders){
 const small=run("small-exact-lattice.js",[n,2,76]).trim().split("\n").map(JSON.parse);
 check(small.length===38&&small.every((v,i)=>v[0]===n&&v[1]===2*(i+1)&&Number.isSafeInteger(v[2])&&v[2]>0),"strict small lattice "+n);
 const last={58:164,59:186,60:194}[n],direct=JSON.parse(run("direct-lattice-certificate.js",[n,78,last]));const nu=BigInt(calibration.normalized.find(v=>v[0]===n)[2]);
 let next=78,min=1000000000;
 for(const v of direct.proven){check(v.n===n&&v.L===next&&v.K>=v.L&&(v.K-v.L)%2===0&&Number.isSafeInteger(v.lower)&&BigInt(v.lower)*100000n>nu,"strict direct lattice "+n);next=v.K+2;min=Math.min(min,v.lower);}
 check(next===last+2&&1000*next>=(n===58?49:54)*n*n,"direct-to-reflection handoff "+n);
 result.push({n,normalizedNaturalUpper:nu.toString(),smallMinimumSlack:Math.min(...small.map(v=>v[2])),smallUnit:1000000,small,directMinimum:min,directUnit:10000000,direct});
 }
 console.log(JSON.stringify({orders,calibration,rangeKernels,capacity,reflection,order58Extra:extra,result},null,2));
}finally{fs.rmSync(cwd,{force:true,recursive:true});}
