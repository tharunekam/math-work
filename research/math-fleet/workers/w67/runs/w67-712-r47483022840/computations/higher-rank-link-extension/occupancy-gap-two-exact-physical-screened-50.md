# Wider screened exact physical integration, rank 20

W67 lower strand, root IN_PROGRESS. Same q,p and directed scale. Exclude the first 160 occupancy types and all exact sparse and screened indices. Increase screening to 50 nonzero leaves, degree 180, 30000 visits; accept the first 20 remaining feasible types. Each retained term is integrated by exact rational convolution. Independent-parent comparison recomputed, credit only positive incremental savings. Prior whole numerator and earlier receipts pinned, not rerun. No streaming performance or optimality claim. Exact downward 60-decimal density bound: 953146836792101876255314782210735126197570450989358276647905/10^60.

Inputs pinned at 7d6b4b7b458abf4040568e23f9689c77a439148a in CLI order:
- occupancy-full-partition-harris.md (03861eff2baa73e4eb662049bc66e309ff0bbfe5)
- occupancy-gap-two-widened-coverage.md (5c291571dad7564ffe058880ae42c9167b064d98)
- occupancy-gap-two-new-roster-120.md (25ed511f97ea00a7d79eb671c6829c4625ddeeef)
- occupancy-gap-two-new-roster-160.md (0b28f379fe85c164a897eb01d0f3395f1a5fbe84)
- occupancy-gap-two-exact-physical-sparse.md (df44cbfea8443b8e9f6f3af126e90281550e865e)
- occupancy-gap-two-exact-physical-screened.md (0e25353ed97fd35704d9005e5bd143f9789146de)

```js
const replay=function(docs){
 const receipt=d=>JSON.parse(d.split("```json\n")[1].split("\n```")[0]);
 const previous=receipt(docs[5]),sparse=receipt(docs[4]);
 const excluded=new Set([...previous.results[0].details,...sparse.results.find(x=>x.r===20).details].map(x=>x.index));
 const raw=docs[4].split("```js\n")[1].split("const fs=require")[0];
 const screen=`
 if(details.length>=20)break;
 let sc=0,sd=0,visits=0,overflow=false,cs=[];
 const deg=h=>h.zero||h.one?0:h.fs.reduce((v,f)=>v+(f.equal?f.n:0),0);
 const sdeg=s.map(deg),ldeg=l.map(deg),pdeg=p.map(row=>row.map(deg));
 function screening(i,d){
  if(overflow)return;
  if(++visits>30000||d>180){overflow=true;return}
  if(i===groups.length){sc++;sd=Math.max(sd,d);if(sc>50)overflow=true;return}
  let m=groups[i].m;
  for(let c=0;c<=m;c++){
   if(c&&s[i].zero||m-c&&s[i].one||c&&l[i].one||c>1&&p[i][i].one||cs.slice(0,i).some((x,j)=>x*c&&p[i][j].one))continue;
   cs[i]=c;
   let dd=d+m*sdeg[i]+c*ldeg[i]+c*(c-1)/2*pdeg[i][i];
   for(let j=0;j<i;j++)dd+=c*cs[j]*pdeg[i][j];
   screening(i+1,dd);
   if(overflow)return;
  }
 }
 screening(0,0);
 if(overflow||sc===0)continue;
 `;
 let mod=raw.replace("input.filter(x=>x[1]===2)","input.filter(x=>x[1]===2&&x[0]===20)")
 .replace("const indices=r===14?[119,121]:[231,265,292,326,370,375,415,423,428,430,432,433,523,526,528];","const indices=Array.from({length:roster.length-160},(_,i)=>i+160).filter(i=>!"+JSON.stringify([...excluded])+".includes(i));")
 .replace("function poly(h){",screen+"function poly(h){")
 .replace("if(sum[0]<0n||sum[0]>sum[1])","if(termCount!==sc||degree>sd)throw Error('screen mismatch');if(sum[0]<0n||sum[0]>sum[1])");
 const prev160=receipt(docs[3]);prev160.results.find(x=>x.r===20).upperNumerator=previous.results[0].upperNumerator;
 const d3=docs[3].replace(/```json\n[\s\S]*?\n```/,"```json\n"+JSON.stringify(prev160)+"\n```");
 return Function(mod+"return replay;")()([docs[0],docs[1],docs[2],d3]);
};
const fs=require('node:fs');
console.log(JSON.stringify(replay(process.argv.slice(2).map(p=>fs.readFileSync(p,'utf8'))),null,2));
```

## Executed receipt
```json
{
  "results": [
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "priorUpper": "36340622291906185196534128320455742630086928618873392432390902621600",
      "upperNumerator": "36340622291906185196534128320455742630086928618873392432390902621600",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "gain": "0",
      "lower25": "9531468367921018762553147",
      "details": [
        {
          "index": 194,
          "type": "5,4,2,2,2,2,2,1",
          "terms": 24,
          "degree": 100,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 2788,
          "integralDenominatorDigits": 2841
        },
        {
          "index": 198,
          "type": "6,3,2,2,2,2,2,1",
          "terms": 24,
          "degree": 141,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 3049,
          "integralDenominatorDigits": 3102
        },
        {
          "index": 232,
          "type": "4,4,3,3,3,2,1",
          "terms": 48,
          "degree": 103,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 2799,
          "integralDenominatorDigits": 2843
        },
        {
          "index": 238,
          "type": "4,4,4,3,2,2,1",
          "terms": 48,
          "degree": 100,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 2549,
          "integralDenominatorDigits": 2598
        },
        {
          "index": 244,
          "type": "5,4,4,2,2,2,1",
          "terms": 48,
          "degree": 103,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 2445,
          "integralDenominatorDigits": 2493
        },
        {
          "index": 248,
          "type": "6,3,3,3,2,2,1",
          "terms": 32,
          "degree": 92,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 2158,
          "integralDenominatorDigits": 2204
        },
        {
          "index": 264,
          "type": "7,3,3,2,2,2,1",
          "terms": 48,
          "degree": 137,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 2640,
          "integralDenominatorDigits": 2686
        },
        {
          "index": 318,
          "type": "6,4,4,3,2,1",
          "terms": 48,
          "degree": 91,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1226,
          "integralDenominatorDigits": 1267
        },
        {
          "index": 344,
          "type": "8,4,3,2,2,1",
          "terms": 24,
          "degree": 101,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1170,
          "integralDenominatorDigits": 1209
        },
        {
          "index": 359,
          "type": "8,3,3,3,2,1",
          "terms": 32,
          "degree": 89,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1532,
          "integralDenominatorDigits": 1571
        }
      ]
    }
  ],
  "nonzero": 376,
  "pruned": 15124,
  "maxDegree": 141,
  "pointChecks": 360
}
```
