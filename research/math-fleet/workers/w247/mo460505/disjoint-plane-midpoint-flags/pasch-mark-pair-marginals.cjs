'use strict';
const assert=require('node:assert/strict');
const {models,range}=require('./pasch-cone-fillings.cjs');
const {sourceFactors}=require('./coupled-pasch-marks.cjs');
const m=models[0], local=sourceFactors(m);
for(const [i,x] of m.lines.entries())for(const p of x)for(const z of x)if(p!==z) {
  let here=0,elsewhere=0,unmarked=0;
  for(const l of m.lines.filter(l=>l!==x && l.includes(p))) {
    const fix=l.filter(q=>{
      const [a,b]=l.filter(v=>v!==q);return m.op[m.op[z][a]][m.op[z][b]]===q;
    });
    assert.ok(fix.length<=1);
    if(fix.length===0)unmarked++;else if(fix[0]===p)here++;else elsewhere++;
  }
  assert.deepEqual([here,elsewhere,unmarked],local.degree[i]===1?[2,1,2]:[0,3,2]);
}
function traits(word) {
  const marks=[...word].map(Number);assert.equal(marks.length,26);
  for(const f of local.tables)assert.equal(f.values[f.ids.reduce((v,id,j)=>v+marks[id]*4**j,0)],0);
  const p=Array(13).fill(0),o=Array(13).fill(0);let r=0,h=0;
  for(let i=0;i<26;i++)if(marks[i]) {
    r++;if(local.degree[i]===3)h++;
    m.lines[i].forEach((x,j)=>(j+1===marks[i]?p:o)[x]++);
  }
  return [r,h,p.reduce((s,n)=>s+n*(n-1)/2,0),p.reduce((s,n,i)=>s+n*o[i],0),o.reduce((s,n)=>s+n*(n-1)/2,0)];
}
const witnesses=[
  {
    "targetH20": 150,
    "denominator": 10,
    "weights": [
      1,
      3,
      1,
      3,
      1,
      1
    ],
    "marks": [
      "00012100301000003000100002",
      "00220212210331210110001222",
      "31010001030002000202020203",
      "11113020112000002033302020",
      "22222222020221212121211020",
      "03302100011333020122001012"
    ]
  },
  {
    "targetH20": 156,
    "denominator": 10,
    "weights": [
      1,
      2,
      1,
      3,
      1,
      2
    ],
    "marks": [
      "20000202120200020100011301",
      "10100302020202133020212121",
      "31010001030002000202020203",
      "11113020112000002033302020",
      "22222222020221212121211020",
      "03302100011333020122001012"
    ]
  },
  {
    "targetH20": 165,
    "denominator": 20,
    "weights": [
      2,
      1,
      8,
      4,
      2,
      3
    ],
    "marks": [
      "00220222220202010101210120",
      "02222222020221212021211020",
      "21102013002030303033020111",
      "01010330020203000002000103",
      "22222222020221212121211020",
      "03302100011333020122001012"
    ]
  }
];
for(const w of witnesses) {
  const rows=w.marks.map(traits), h20=w.targetH20;
  const goal=[312,h20,2*h20-156,1248-4*h20,312+2*h20];
  assert.ok(w.weights.every(n=>n>0));
  assert.equal(w.weights.reduce((a,b)=>a+b),w.denominator);
  for(let j=0;j<5;j++)assert.equal(20*rows.reduce((s,row,i)=>s+w.weights[i]*row[j],0),w.denominator*goal[j]);
  w.features=rows;w.targetTimes20=goal;
}
console.log(JSON.stringify(witnesses,null,2));
