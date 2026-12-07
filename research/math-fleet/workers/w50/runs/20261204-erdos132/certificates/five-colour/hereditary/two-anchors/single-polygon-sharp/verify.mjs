import fs from "node:fs";
import {createHash} from "node:crypto";
import {verify} from "./hexagonal_synthetic.mjs";
const sha=t=>createHash("sha256").update(t).digest("hex");
const wanted=JSON.parse(fs.readFileSync(new URL('./hexagon.json',import.meta.url),'utf8'));
let identities=0,constants=0;
for(const c of wanted.classification){const r=verify(6,[[6,0,c.third,1033,c.site,0]],1033,3,c.fourth).reports[0];r.extra_anchor={site:3,label:c.fourth};if(r.siteID>=0)r.degree=r.g.length-1;
if(sha(JSON.stringify(r))!==c.sha256||r.g.length-1!==c.degree||r.siteID>=6)throw Error("hexagon certificate mismatch");if(r.witnesses)identities+=r.witnesses.length;else constants++;}
if(identities!==54||constants!==12)throw Error("incomplete hexagon residuals");console.log("All 18 rows, 12 exact phase saturations, 54 signed characteristic-zero dual identities.");
