const fs=require("node:fs"),path=require("node:path");
const {words,parseDirections}=require("./lift.js"),{directLifts}=require("./catalogue-lifts.js"),{terminalDirect}=require("./terminal-direct.js"),{degreeTerm171}=require("./H10-degree.js");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8"),json=n=>JSON.parse(read(n));
function keys(rows){return rows.map(r=>r.R.join(",")+"/"+r.H.slice().sort((a,b)=>a-b).join(",")).sort();}
function add(sum,c){for(const[k,v] of Object.entries(c))sum[k]=(sum[k]||0)+v;}
function census(){const ctr=json("source-strata.json"),out=[];
 for(const s of ctr){const W=words(read(s.file)),D=parseDirections(s.E,s.H,W,s.E===99?read("E99-rows.tsv"):null);
 for(const target of [131,132]){const rows=[],q=directLifts(W,D,s.H,target,0,D.length,r=>rows.push(r));if(q.orientations!==D.length||q.admitted!==rows.length)throw Error("census count");
 if(target===131&&rows.length)throw Error("irregular E131 in this source stratum");if(target===132&&JSON.stringify(keys(rows))!==JSON.stringify(keys(json(s.physical))))throw Error("physical E132 parent mismatch "+s.E+"/"+s.H);
 out.push({E:s.E,H:s.H,target,...q});}}
 return out;
}
function terminal(){const out=[];for(const s of json("source-strata.json")){const rows=json(s.physical),h9={},h10={};for(const row of rows){const a=terminalDirect(row,132,170),b=degreeTerm171(row);if(a.accepted)throw Error("H9 witness");add(h9,a);add(h10,b);}out.push({E:s.E,H:s.H,parents:rows.length,h9,h10});}return out;}
function incidence(){const {signedIncidences}=require("./signed-incidence.js"),rows=[];for(let a=1;a<=5;a++)for(let b=a;b<=5;b++)for(let i=1;i<=a;i++)if(a+b>=5&&a+b-i<=9){const r=signedIncidences(a,b,i);if(r.examples.length)throw Error("unexpected legal incidence");rows.push({a,b,intersection:i,...r.stats});}const ref=json("signed-receipt.json");if(JSON.stringify(rows)!==JSON.stringify(ref.families))throw Error("incidence receipt");return ref.total;}
const modes={census,terminal,incidence};const name=process.argv[2]||"incidence";if(!Object.hasOwn(modes,name))throw Error("use census, terminal or incidence");console.log(JSON.stringify(modes[name](),null,2));
