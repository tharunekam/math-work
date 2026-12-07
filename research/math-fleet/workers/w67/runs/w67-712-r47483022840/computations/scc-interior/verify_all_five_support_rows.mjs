import { decision } from "./five_support_local_cover.mjs";
import { probe } from "./verify_four_mark_five_support.mjs";
export function cases(record) { return record.cores.flatMap(o=>o.ext.flatMap(([a,b,d,A,B])=>[...(10*A[0]>27*A[1]?[[o.core,a,b,d,27,12]]:[]),...(10*B[0]>27*B[1]?[[o.core,a,b,d,12,27]]:[])]));}
export function verifyRange(record,start,end){const all=cases(record);if(all.length!==1399)throw Error("wrong census size");return all.slice(start,end).map(row=>[...row,decision(...row)]);}
if(import.meta.url===new URL("file:"+process.argv[1]).href)console.log(JSON.stringify(verifyRange(probe(),Number(process.argv[2]||0),Number(process.argv[3]||1399))));