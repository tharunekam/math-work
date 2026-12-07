import {readFileSync} from "node:fs";
import {collapse} from "./six_mark_prefix_collapse.mjs";
import {buildSquareBranches,certifyMask} from "./six_mark_fine_star.mjs";
const expected=JSON.parse(readFileSync(new URL("./six_mark_fine_singleton_receipt.json",import.meta.url),"utf8"));const L=[1,2,4,3,5,6,7],mask=123,local=buildSquareBranches(L);const rows=Array.from({length:32},(_,i)=>({status:"closed",...certifyMask(L,mask,local,"audit",[19,10],18,5,i.toString(2).padStart(5,"0"))}));if(JSON.stringify(rows)!==JSON.stringify(expected.rows)||JSON.stringify(collapse(rows,5))!==JSON.stringify(expected.complete))throw Error("replay mismatch");console.log(JSON.stringify(expected.complete));
