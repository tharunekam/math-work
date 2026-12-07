import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import vm from "node:vm";
const src=readFileSync(new URL("verify_unequal_five_shapes.mjs",import.meta.url),"utf8");
const oid=createHash("sha1").update("blob "+Buffer.byteLength(src)+"\0").update(src).digest("hex");
if(oid!=="3159828ba19fc800f90feb76e352cfedaabcbdd9")throw Error("source identity changed");
const cut=src.indexOf('import {readFileSync}');
if(cut<=0)throw Error("source boundary changed");
const run=src.slice(0,cut)+`
const cases=unequalShapes().filter(q=>q.extra===1&&q.labels.includes(4)&&!q.labels.includes(1));
cases.map(c=>({...c, zeroOwner:false,...certifyMask(c.labels,c.active,buildCoverCatalogue(c.labels),"catalogue",false)}));
`;
const results=vm.runInNewContext(run);
const expected=JSON.parse(readFileSync(new URL("unequal-five-shapes-catalogue.json",import.meta.url),"utf8"));
if(JSON.stringify(results)!==JSON.stringify(expected))throw Error("catalogue receipt mismatch");
console.log(results.length,results.reduce((s,c)=>s+c.nodes,0),"verified");
