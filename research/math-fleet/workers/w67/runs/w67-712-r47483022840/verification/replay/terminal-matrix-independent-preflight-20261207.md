# Independent arithmetic preflight of the pinned terminal matrices

This is a connector-side exact BigInt check of the literal row and column data in the two pinned Lean modules, not a Lean compiler receipt or an axiom audit. The current core manifest blob is `217c103672d4c0cb24a7678e6c246f66d8c20ba7`. The source blobs below match the manifest. The local executor could not find Lean or Lake, and DNS resolution of the official release host failed. The checked-in replay remains the next obligation. No geometric row inequality has been proved by this arithmetic check.

The computation checks consecutive row/column indices, nonnegative row multipliers, coefficient vector lengths, complete parsing of each column block, the ordered block list, every declared block lower bound, and the strict weighted upper/lower gap. For any positive common denominator D and each variable in [0,D], the weighted column sum is at least D times the sum of negative coefficients; the row upper bounds imply at most D times the weighted right side. The strict gap contradicts both. This is conditional on the supplied rows.

Executed JavaScript function (exact integer arithmetic):

```js
function checkMatrix(source) {
  const rows = [...source.split("def block000")[0].matchAll(/⟨(\d+), (\d+), (-?\d+)⟩/g)].map(m=>m.slice(1).map(BigInt));
  if(!rows.length||rows.some(([idx,w],i)=>idx!==BigInt(i)||w<0n))throw Error("invalid row enumeration");
  const defs=[...source.matchAll(/def (block\d+) : Block rows where\s+columns := \[([\s\S]*?)\]\s+lower := (-?\d+)\s+checked := by decide/g)];
  const list=source.match(/def blocks : List \(Block rows\) := \[([\s\S]*?)\]/)[1].match(/block\d+/g);
  if(defs.length!==list.length||defs.some((m,i)=>m[1]!==list[i]))throw Error("block order mismatch");
  let columnCount=0,lower=0n,negativeColumns=0;
  const blockChecks=[];
  for(const [,name,body,declared] of defs){
    const cols=[...body.matchAll(/⟨(\d+), \[([-\d,\s]+)\]⟩/g)];
    if(!cols.length||body.replace(/⟨\d+, \[[-\d,\s]+\]⟩/g,"").replace(/[\s,]/g,"")!=="")throw Error("unparsed column data");
    let sum=0n;
    for(const [,index,raw] of cols){
      const a=raw.split(",").map(x=>BigInt(x.trim()));
      if(BigInt(index)!==BigInt(columnCount)||a.length!==rows.length)throw Error("column order or dimension mismatch");
      const charge=rows.reduce((acc,[i,w])=>acc+w*a[Number(i)],0n);
      if(charge<0n){sum+=charge;negativeColumns++;}
      columnCount++;
    }
    if(sum!==BigInt(declared))throw Error("incorrect lower in "+name);
    lower+=sum;
    blockChecks.push({name,columns:cols.length,lower:String(sum)});
  }
  const upper=rows.reduce((acc,[,w,b])=>acc+w*b,0n);
  if(upper>=lower)throw Error("strict certificate fails");
  return {rows:rows.length,columns:columnCount,blocks:defs.length,negativeColumns,weightedUpper:String(upper),boxLower:String(lower),strictGap:String(lower-upper),blockChecks};
}
```

Actual returned results (no compiler process was launched):

```json
[
  {
    "name": "TerminalFiveHole7758",
    "blob": "39e96536fbcf94609784d5cf7b4ad5f6d4493340",
    "rows": 32,
    "columns": 1190,
    "blocks": 75,
    "negativeColumns": 691,
    "weightedUpper": "-204534",
    "boxLower": "-67218",
    "strictGap": "137316",
    "blockChecks": [
      {
        "name": "block000",
        "columns": 16,
        "lower": "-4"
      },
      {
        "name": "block001",
        "columns": 16,
        "lower": "-49"
      },
      {
        "name": "block002",
        "columns": 16,
        "lower": "-454"
      },
      {
        "name": "block003",
        "columns": 16,
        "lower": "-463"
      },
      {
        "name": "block004",
        "columns": 16,
        "lower": "-2250"
      },
      {
        "name": "block005",
        "columns": 16,
        "lower": "-1998"
      },
      {
        "name": "block006",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block007",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block008",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block009",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block010",
        "columns": 16,
        "lower": "-2"
      },
      {
        "name": "block011",
        "columns": 16,
        "lower": "-24"
      },
      {
        "name": "block012",
        "columns": 16,
        "lower": "-71"
      },
      {
        "name": "block013",
        "columns": 16,
        "lower": "-398"
      },
      {
        "name": "block014",
        "columns": 16,
        "lower": "-450"
      },
      {
        "name": "block015",
        "columns": 16,
        "lower": "-750"
      },
      {
        "name": "block016",
        "columns": 16,
        "lower": "-600"
      },
      {
        "name": "block017",
        "columns": 16,
        "lower": "-400"
      },
      {
        "name": "block018",
        "columns": 16,
        "lower": "-521"
      },
      {
        "name": "block019",
        "columns": 16,
        "lower": "-1636"
      },
      {
        "name": "block020",
        "columns": 16,
        "lower": "-2284"
      },
      {
        "name": "block021",
        "columns": 16,
        "lower": "-3022"
      },
      {
        "name": "block022",
        "columns": 16,
        "lower": "-1536"
      },
      {
        "name": "block023",
        "columns": 16,
        "lower": "-2037"
      },
      {
        "name": "block024",
        "columns": 16,
        "lower": "-172"
      },
      {
        "name": "block025",
        "columns": 16,
        "lower": "-4"
      },
      {
        "name": "block026",
        "columns": 16,
        "lower": "-34"
      },
      {
        "name": "block027",
        "columns": 16,
        "lower": "-94"
      },
      {
        "name": "block028",
        "columns": 16,
        "lower": "-140"
      },
      {
        "name": "block029",
        "columns": 16,
        "lower": "-170"
      },
      {
        "name": "block030",
        "columns": 16,
        "lower": "-252"
      },
      {
        "name": "block031",
        "columns": 16,
        "lower": "-950"
      },
      {
        "name": "block032",
        "columns": 16,
        "lower": "-760"
      },
      {
        "name": "block033",
        "columns": 16,
        "lower": "-914"
      },
      {
        "name": "block034",
        "columns": 16,
        "lower": "-5"
      },
      {
        "name": "block035",
        "columns": 16,
        "lower": "-5"
      },
      {
        "name": "block036",
        "columns": 16,
        "lower": "-63"
      },
      {
        "name": "block037",
        "columns": 16,
        "lower": "-229"
      },
      {
        "name": "block038",
        "columns": 16,
        "lower": "-204"
      },
      {
        "name": "block039",
        "columns": 16,
        "lower": "-504"
      },
      {
        "name": "block040",
        "columns": 16,
        "lower": "-269"
      },
      {
        "name": "block041",
        "columns": 16,
        "lower": "-443"
      },
      {
        "name": "block042",
        "columns": 16,
        "lower": "-768"
      },
      {
        "name": "block043",
        "columns": 16,
        "lower": "-2485"
      },
      {
        "name": "block044",
        "columns": 16,
        "lower": "-2394"
      },
      {
        "name": "block045",
        "columns": 16,
        "lower": "-2535"
      },
      {
        "name": "block046",
        "columns": 16,
        "lower": "-1506"
      },
      {
        "name": "block047",
        "columns": 16,
        "lower": "-74"
      },
      {
        "name": "block048",
        "columns": 16,
        "lower": "-120"
      },
      {
        "name": "block049",
        "columns": 16,
        "lower": "-287"
      },
      {
        "name": "block050",
        "columns": 16,
        "lower": "-284"
      },
      {
        "name": "block051",
        "columns": 16,
        "lower": "-258"
      },
      {
        "name": "block052",
        "columns": 16,
        "lower": "-524"
      },
      {
        "name": "block053",
        "columns": 16,
        "lower": "-1324"
      },
      {
        "name": "block054",
        "columns": 16,
        "lower": "-741"
      },
      {
        "name": "block055",
        "columns": 16,
        "lower": "-840"
      },
      {
        "name": "block056",
        "columns": 16,
        "lower": "-1652"
      },
      {
        "name": "block057",
        "columns": 16,
        "lower": "-1295"
      },
      {
        "name": "block058",
        "columns": 16,
        "lower": "-1782"
      },
      {
        "name": "block059",
        "columns": 16,
        "lower": "-2660"
      },
      {
        "name": "block060",
        "columns": 16,
        "lower": "-5364"
      },
      {
        "name": "block061",
        "columns": 16,
        "lower": "-1986"
      },
      {
        "name": "block062",
        "columns": 16,
        "lower": "-1729"
      },
      {
        "name": "block063",
        "columns": 16,
        "lower": "-3703"
      },
      {
        "name": "block064",
        "columns": 16,
        "lower": "-2321"
      },
      {
        "name": "block065",
        "columns": 16,
        "lower": "-1746"
      },
      {
        "name": "block066",
        "columns": 16,
        "lower": "-225"
      },
      {
        "name": "block067",
        "columns": 16,
        "lower": "-1014"
      },
      {
        "name": "block068",
        "columns": 16,
        "lower": "-2080"
      },
      {
        "name": "block069",
        "columns": 16,
        "lower": "-1360"
      },
      {
        "name": "block070",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block071",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block072",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block073",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block074",
        "columns": 6,
        "lower": "0"
      }
    ]
  },
  {
    "name": "TerminalFiveHole8952",
    "blob": "815517af9ae3f12f83e860f7370310432f6df0c8",
    "rows": 17,
    "columns": 1436,
    "blocks": 90,
    "negativeColumns": 812,
    "weightedUpper": "-261915",
    "boxLower": "-31644",
    "strictGap": "230271",
    "blockChecks": [
      {
        "name": "block000",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block001",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block002",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block003",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block004",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block005",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block006",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block007",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block008",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block009",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block010",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block011",
        "columns": 16,
        "lower": "-16"
      },
      {
        "name": "block012",
        "columns": 16,
        "lower": "-24"
      },
      {
        "name": "block013",
        "columns": 16,
        "lower": "-72"
      },
      {
        "name": "block014",
        "columns": 16,
        "lower": "-168"
      },
      {
        "name": "block015",
        "columns": 16,
        "lower": "-204"
      },
      {
        "name": "block016",
        "columns": 16,
        "lower": "-304"
      },
      {
        "name": "block017",
        "columns": 16,
        "lower": "-169"
      },
      {
        "name": "block018",
        "columns": 16,
        "lower": "-31"
      },
      {
        "name": "block019",
        "columns": 16,
        "lower": "-322"
      },
      {
        "name": "block020",
        "columns": 16,
        "lower": "-290"
      },
      {
        "name": "block021",
        "columns": 16,
        "lower": "-504"
      },
      {
        "name": "block022",
        "columns": 16,
        "lower": "-1178"
      },
      {
        "name": "block023",
        "columns": 16,
        "lower": "-1818"
      },
      {
        "name": "block024",
        "columns": 16,
        "lower": "-523"
      },
      {
        "name": "block025",
        "columns": 16,
        "lower": "-154"
      },
      {
        "name": "block026",
        "columns": 16,
        "lower": "-640"
      },
      {
        "name": "block027",
        "columns": 16,
        "lower": "-702"
      },
      {
        "name": "block028",
        "columns": 16,
        "lower": "-1658"
      },
      {
        "name": "block029",
        "columns": 16,
        "lower": "-2007"
      },
      {
        "name": "block030",
        "columns": 16,
        "lower": "-239"
      },
      {
        "name": "block031",
        "columns": 16,
        "lower": "-227"
      },
      {
        "name": "block032",
        "columns": 16,
        "lower": "-348"
      },
      {
        "name": "block033",
        "columns": 16,
        "lower": "-776"
      },
      {
        "name": "block034",
        "columns": 16,
        "lower": "-109"
      },
      {
        "name": "block035",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block036",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block037",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block038",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block039",
        "columns": 16,
        "lower": "-6"
      },
      {
        "name": "block040",
        "columns": 16,
        "lower": "-8"
      },
      {
        "name": "block041",
        "columns": 16,
        "lower": "-24"
      },
      {
        "name": "block042",
        "columns": 16,
        "lower": "-26"
      },
      {
        "name": "block043",
        "columns": 16,
        "lower": "-16"
      },
      {
        "name": "block044",
        "columns": 16,
        "lower": "-48"
      },
      {
        "name": "block045",
        "columns": 16,
        "lower": "-60"
      },
      {
        "name": "block046",
        "columns": 16,
        "lower": "-16"
      },
      {
        "name": "block047",
        "columns": 16,
        "lower": "-36"
      },
      {
        "name": "block048",
        "columns": 16,
        "lower": "-16"
      },
      {
        "name": "block049",
        "columns": 16,
        "lower": "-8"
      },
      {
        "name": "block050",
        "columns": 16,
        "lower": "-50"
      },
      {
        "name": "block051",
        "columns": 16,
        "lower": "-112"
      },
      {
        "name": "block052",
        "columns": 16,
        "lower": "-108"
      },
      {
        "name": "block053",
        "columns": 16,
        "lower": "-256"
      },
      {
        "name": "block054",
        "columns": 16,
        "lower": "-190"
      },
      {
        "name": "block055",
        "columns": 16,
        "lower": "-184"
      },
      {
        "name": "block056",
        "columns": 16,
        "lower": "-130"
      },
      {
        "name": "block057",
        "columns": 16,
        "lower": "-140"
      },
      {
        "name": "block058",
        "columns": 16,
        "lower": "-430"
      },
      {
        "name": "block059",
        "columns": 16,
        "lower": "-1076"
      },
      {
        "name": "block060",
        "columns": 16,
        "lower": "-1216"
      },
      {
        "name": "block061",
        "columns": 16,
        "lower": "-922"
      },
      {
        "name": "block062",
        "columns": 16,
        "lower": "-636"
      },
      {
        "name": "block063",
        "columns": 16,
        "lower": "-462"
      },
      {
        "name": "block064",
        "columns": 16,
        "lower": "-580"
      },
      {
        "name": "block065",
        "columns": 16,
        "lower": "-1856"
      },
      {
        "name": "block066",
        "columns": 16,
        "lower": "-1456"
      },
      {
        "name": "block067",
        "columns": 16,
        "lower": "-950"
      },
      {
        "name": "block068",
        "columns": 16,
        "lower": "-298"
      },
      {
        "name": "block069",
        "columns": 16,
        "lower": "-912"
      },
      {
        "name": "block070",
        "columns": 16,
        "lower": "-387"
      },
      {
        "name": "block071",
        "columns": 16,
        "lower": "-3"
      },
      {
        "name": "block072",
        "columns": 16,
        "lower": "-80"
      },
      {
        "name": "block073",
        "columns": 16,
        "lower": "-138"
      },
      {
        "name": "block074",
        "columns": 16,
        "lower": "-102"
      },
      {
        "name": "block075",
        "columns": 16,
        "lower": "-312"
      },
      {
        "name": "block076",
        "columns": 16,
        "lower": "-204"
      },
      {
        "name": "block077",
        "columns": 16,
        "lower": "-662"
      },
      {
        "name": "block078",
        "columns": 16,
        "lower": "-646"
      },
      {
        "name": "block079",
        "columns": 16,
        "lower": "-1106"
      },
      {
        "name": "block080",
        "columns": 16,
        "lower": "-585"
      },
      {
        "name": "block081",
        "columns": 16,
        "lower": "-224"
      },
      {
        "name": "block082",
        "columns": 16,
        "lower": "-34"
      },
      {
        "name": "block083",
        "columns": 16,
        "lower": "-576"
      },
      {
        "name": "block084",
        "columns": 16,
        "lower": "-476"
      },
      {
        "name": "block085",
        "columns": 16,
        "lower": "-1398"
      },
      {
        "name": "block086",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block087",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block088",
        "columns": 16,
        "lower": "0"
      },
      {
        "name": "block089",
        "columns": 12,
        "lower": "0"
      }
    ]
  }
]
```
