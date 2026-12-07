import { readFileSync } from "node:fs";
function certificates(text) {
  const rows = text.trimEnd().split(/\r?\n/);
  if (rows.shift() !== "F,C,first_length,period") throw Error("invalid CSV header");
  const result = [];
  const factor = n => {
    const fs = [];
    for (let p=2;p*p<=n;p++) {
      if(n%p) continue;
      let k=0;
      do {k++; n/=p;} while(n%p===0);
      fs.push([p,k]);
    }
    if(n>1) fs.push([n,1]);
    return fs;
  };
  let prev=1;
  for(const line of rows) {
    const v=line.split(",");
    if(v.length!==4||v.some(a=>!/^[1-9]\d*$/.test(a))) throw Error("invalid input");
    const [F,C,first,period]=v.map(Number);
    if(![F,C,first,period].every(Number.isSafeInteger)||F<=prev||F>100000000)throw Error("bad ordered prefix");
    prev=F;
    const original=factor(F).map(([p,k])=>String(p)+String(k)).join("");
    if(original!==String(C))throw Error("bad encoded prefix");
    const witness=factor(C).find(([p,k])=>p!==2&&p!==5&&k===1);
    if(!witness) throw Error("missing simple prime");
    const p=witness[0];
    result.push([F,C,first,period,p,C/p]);
  }
  if(result.length!==937)throw Error("input family count is incomplete");
  return result;
}
const rows = certificates(readFileSync(new URL("../../all-families-100m.csv", import.meta.url), "utf8"));
const table = "F,C,first_length,period,p,C_over_p\n" + rows.map(row => row.join(",")).join("\n") + "\n";
if (table !== readFileSync(new URL("./saturation-witnesses.csv", import.meta.url), "utf8")) throw Error("stored witnesses differ");
console.log(JSON.stringify({families: rows.length, largest_witness: Math.max(...rows.map(row => row[4]))}));
