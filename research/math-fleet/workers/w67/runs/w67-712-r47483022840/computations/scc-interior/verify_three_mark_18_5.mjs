import {readFileSync} from "node:fs";
import {verify} from "./stationary_rectangle_verifier.mjs";
const data=JSON.parse(readFileSync(new URL("three_mark_18_5_certificates.json",import.meta.url),"utf8"));
const domains=[[[13,4],[17,5],[119,100],[9,5]],[[13,4],[17,5],[9,5],[39,20]],[[13,4],[17,5],[39,20],[2,1]],[[17,5],[7,2],[119,100],[9,5]],[[17,5],[7,2],[9,5],[39,20]],[[17,5],[7,2],[39,20],[2,1]],[[7,2],[18,5],[119,100],[9,5]],[[7,2],[18,5],[9,5],[39,20]],[[7,2],[18,5],[39,20],[2,1]]];
console.log(JSON.stringify(verify(data,domains,true),null,2));
