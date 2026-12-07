import {readFileSync} from "node:fs";
import * as coarse from "./six_mark_star_price.mjs";
import * as fine from "./six_mark_fine_star.mjs";
import {collapse} from "./six_mark_prefix_collapse.mjs";
const expected=JSON.parse(readFileSync(new URL("./six_mark_terminal_receipt.json",import.meta.url),"utf8"));
const phases=[["coarse",coarse,[17,10],[63,16]],["fine",fine,[19,10],[18,5]]];
if(expected.length!==6)throw Error("expected six full decisions");
for(const [stage,api,B,A] of phases){const cases=api.cases();if(cases.length!==3)throw Error("expected three orbits");for(let i=0;i<cases.length;i++){const [L,m]=cases[i],local=api.buildSquareBranches(L),row=expected.find(x=>x.stage===stage&&x.i===i);if(!row)throw Error("missing stage/orbit");const go=prefix=>api.certifyMask(L,m,local,"audit",B,...A,prefix);let r;if(row.root){r=go("");if(JSON.stringify(r)!==JSON.stringify(row.root))throw Error("root receipt mismatch");r={nodes:r.nodes,leaves:(r.nodes+1)/2,depth:r.depth,exclusions:r.exclusions};}else{const results=Array.from({length:32},(_,k)=>({status:"closed",...go(k.toString(2).padStart(5,"0"))}));if(JSON.stringify(results)!==JSON.stringify(row.rows))throw Error("prefix receipt mismatch");r=collapse(results,5);}if(JSON.stringify(r)!==JSON.stringify(row.complete))throw Error("aggregate mismatch");console.log(JSON.stringify({stage,orbit:i,...r}));}}
