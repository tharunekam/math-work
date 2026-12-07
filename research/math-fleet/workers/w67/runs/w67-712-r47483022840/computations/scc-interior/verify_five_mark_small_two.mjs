import {buildSquareBranches,certifyMask,cases} from "./singleton_extension_capacity.mjs";
const work=cases();
if(work.length!==12)throw Error("five-mark orbit count");
const rows=work.map(([labels,mask])=>certifyMask(labels,mask,buildSquareBranches(labels),"audit",[2,1]));
console.log(JSON.stringify(rows,null,2));
