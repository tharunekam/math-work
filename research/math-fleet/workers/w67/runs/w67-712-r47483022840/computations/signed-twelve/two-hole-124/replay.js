const fs=require("node:fs"),path=require("node:path"),{sharpE124,sharpCases}=require("./domains.js");
const cases=sharpCases(),manifest=JSON.parse(fs.readFileSync(path.join(__dirname,"manifest.json"),"utf8"));let marks=0,nodes=0;
for(const [i,g]of cases.entries()){const expected=JSON.parse(fs.readFileSync(path.join(__dirname,"case-"+i+".json"),"utf8"));if(JSON.stringify(g.H)!==JSON.stringify(expected.histogram)||g.rows.length!==expected.cases.length)throw Error("histogram");
for(const [j,d]of g.rows.entries()){const result=sharpE124(d),e=expected.cases[j];if(JSON.stringify(d)!==JSON.stringify(e.d)||result.nodes!==e.nodes||result.solutions!==0||e.solutions!==0)throw Error("case mismatch");marks++;nodes+=result.nodes;}}
if(cases.length!==30||manifest.length!==30||marks!==3752||nodes!==1377)throw Error("coverage");console.log(JSON.stringify({histograms:30,marks,nodes,solutions:0}));
