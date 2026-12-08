"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {collectNamed35}=require("../rank-six-34-directed/replay-named-complete.cjs");
const read=rel=>JSON.parse(fs.readFileSync(path.join(__dirname,rel),"utf8"));
const files=(name,re)=>fs.readdirSync(path.join(__dirname,name)).filter(f=>re.test(f)).sort().map(f=>read(name+"/"+f));
const geometry=read("short-geometry.json"),data=read("extended-pool.json"),traces=[...data.composed,...files("compositions",/^by-prime-\d+\.json$/),...files("traces",/^fresh-\d+\.json$/)];
const priorRoots=[...read("../rank-six-33-tip-obstructions.json").rootChecks,...read("../rank-six-late-candidates.json").supplementaryRootCases,...files("../rank-six-spare35-roots",/^product-\d+\.json$/),...files("../rank-six-34-directed/roots",/^root-\d+\.json$/)];
const newRoots=files("roots",/^root-\d+\.json$/),receipt=collectNamed35({geometry,data,traces,priorRoots,newRoots});
assert.deepEqual(receipt,read("named-complete.json"));
const allRows=["level2-32","level2-33","level3-32"].flatMap(n=>files(n,/^range-\d+\.json$/).flatMap(z=>z.rows)).filter(z=>z.forms?.length);
const remaining=Object.fromEntries([32,33].map(k=>[k,[...new Set(allRows.filter(z=>z.origin[0]===k).map(z=>z.origin[1]))].sort((a,b)=>a-b)]));
assert.deepEqual(remaining,read("remaining-origins.json").shorter);assert.equal(remaining[32].length+remaining[33].length+28,46);
if(process.argv.includes("--full")){
 const source=fs.readFileSync(path.join(__dirname,"../replay-rank-six-33-tip-obstructions.cjs"),"utf8"),a=Function(source.slice(source.indexOf("function quadraticTrace"),source.indexOf("function exactFloorRoot"))+"\nreturn {tracePair,quadraticTrace,cTipProfile}")();
 for(const d of geometry.discriminants){const scalar=a.cTipProfile([d],geometry.pool,a.tracePair),quadratic=a.cTipProfile([d],geometry.pool,a.quadraticTrace),expected=traces.find(z=>String(z.prime)===d);assert.deepEqual(scalar,quadratic);for(const k of ["trace","residue","gcd"])assert.equal(scalar.rows[0][k],expected[k]);}
 const {checkRootProduct,rootFilter,exactFloorRoot}=require("../rank-six-spare35-roots/filter.cjs"),C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),f=rootFilter(C);
 for(const t of geometry.products){const rr=checkRootProduct(t,C,f,exactFloorRoot);assert.deepEqual(rr.hits,[]);const raw=newRoots.find(z=>z.tip===t);if(raw)assert.deepEqual(rr,raw);}
}
console.log(receipt,remaining);
