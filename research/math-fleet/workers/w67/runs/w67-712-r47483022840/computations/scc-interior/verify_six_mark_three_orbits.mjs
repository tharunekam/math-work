import {readFileSync} from "node:fs";
import * as coarse from "./six_mark_star_price.mjs";
import * as fine from "./six_mark_fine_star.mjs";
const cases=JSON.parse(readFileSync(new URL("./six_mark_three_orbit_results.json",import.meta.url),"utf8"));
for(const row of cases){const api=row.stage==="coarse"?coarse:fine;const {labels,activeMask}=row.r;const actual=api.certifyMask(labels,activeMask,api.buildSquareBranches(labels),"audit",row.smallLower,...row.cap);if(JSON.stringify(actual)!==JSON.stringify(row.r))throw Error("orbit receipt mismatch");console.log(row.stage,activeMask,actual.nodes);}
