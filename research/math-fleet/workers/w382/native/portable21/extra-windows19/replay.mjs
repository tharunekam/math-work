/** Reproduce the four translated middle intervals on any range or on the whole catalogue. */
import {orderedLeft,cap23} from "../../forty-attainers/physical.mjs";
import {enumerateRight} from "../../forty-attainers/right.mjs";

const {catalog,leftHash}=orderedLeft(21), cap=cap23();
const selected=process.argv.slice(2).map(Number);
const ranges=selected.length ? selected : Array.from({length:127},(_,i)=>i);
if (ranges.some(n=>!Number.isInteger(n)||n<0||n>=127) || new Set(ranges).size!==ranges.length)
  throw Error("Range numbers must be distinct integers between 0 and 126");
for (const range of ranges) {
  const start=range*65536,stop=Math.min(start+65536,catalog.length);
  const {masks,...counts}=enumerateRight(catalog.subarray(start,stop),cap,20,[7,4,2,9]);
  if (masks.length || counts.leaves*2-counts.nodes!==counts.words) throw Error("Incomplete right refutation");
  console.log(JSON.stringify({range,start,stop,leftHash,...counts}));
}
