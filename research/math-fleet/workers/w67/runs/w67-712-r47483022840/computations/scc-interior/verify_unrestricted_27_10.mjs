import {readFileSync} from "node:fs";
import {verify} from "./stationary_rectangle_verifier.mjs";
const data=JSON.parse(readFileSync(new URL("unrestricted_27_10_certificates.json",import.meta.url),"utf8"));
const domains=[[[8,3],[27,10],[129,100],[12,5]],[[8,3],[27,10],[12,5],[51,20]],[[8,3],[27,10],[51,20],[13,5]],[[8,3],[27,10],[13,5],[8,3]],[[8,3],[161,60],[8,3],[161,60]],[[161,60],[27,10],[8,3],[161,60]],[[161,60],[27,10],[161,60],[27,10]]];
console.log(JSON.stringify(verify(data,domains,false),null,2));
