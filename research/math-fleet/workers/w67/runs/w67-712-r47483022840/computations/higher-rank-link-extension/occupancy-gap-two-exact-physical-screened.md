# Screened mesh-free physical count states, rank 20

Root IN_PROGRESS; W67 lower strand. Preserve q=88, p, all earlier credits and exact directed scale. Reproduce the entire preceding sparse receipt before evaluating new occupancy types. Screen the uncredited indices >=160 in descending occupancy weight order (excluding all fifteen earlier exact candidates). Recursively enumerate the structurally nonzero count states before constructing any polynomial; reject a candidate if the search exceeds 10000 nodes, if a partial degree bound exceeds 160, or if there are more than 20 surviving leaves. Each partial degree is a sum of nonnegative contributions from required primitive and complementary factors; the degree of a nonconstant complement is at most the primitive degree, and both are zero for constant factors. This safely bounds the final degree, and rejecting a candidate forfeits only possible improvements, not validity. Evaluate the first 60 eligible nonempty types, or all if fewer. Require the exact leaf count and degree bound to agree with the full convolution. For each new type subtract only W max(0,L_exact-U), where U is recomputed by the existing independent-parent upper comparison and L_exact is rounded down after exact integration. No overlapping credit. The previous whole numerator is pinned, not a new computation of the entire construction. Full root and optimality remain open.

Pinned input documents at 1dc7755bc4ba447d2fe3181814e281a7f117a3d6 in CLI order:
- occupancy-full-partition-harris.md (03861eff2baa73e4eb662049bc66e309ff0bbfe5)
- occupancy-gap-two-widened-coverage.md (5c291571dad7564ffe058880ae42c9167b064d98)
- occupancy-gap-two-new-roster-120.md (25ed511f97ea00a7d79eb671c6829c4625ddeeef)
- occupancy-gap-two-new-roster-160.md (0b28f379fe85c164a897eb01d0f3395f1a5fbe84)
- occupancy-gap-two-exact-physical-sparse.md (df44cbfea8443b8e9f6f3af126e90281550e865e)

```js
const replay=function(docs) {
 const old=JSON.parse(docs[4].split("```json\n")[1].split("\n```")[0]);
 const raw=docs[4].split("```js\n")[1].split("const fs=require")[0];
 const oldReplay=Function(raw+"return replay;")();
 if(JSON.stringify(oldReplay(docs.slice(0,4)))!==JSON.stringify(old))throw Error("baseline mismatch");
 const skipped=new Set(old.results.find(x=>x.r===20).details.map(x=>x.index));
 const screen=`
 if(details.length>=60)break;
 let sc=0,sd=0,visits=0,overflow=false,cs=[];
 const deg=h=>h.zero||h.one?0:h.fs.reduce((v,f)=>v+(f.equal?f.n:0),0);
 const sdeg=s.map(deg),ldeg=l.map(deg),pdeg=p.map(row=>row.map(deg));
 function screening(i,d){
  if(overflow)return;
  if(++visits>10000||d>160){overflow=true;return}
  if(i===groups.length){sc++;sd=Math.max(sd,d);if(sc>20)overflow=true;return}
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
 .replace("const indices=r===14?[119,121]:[231,265,292,326,370,375,415,423,428,430,432,433,523,526,528];","const indices=Array.from({length:roster.length-160},(_,i)=>i+160).filter(i=>!"+JSON.stringify([...skipped])+".includes(i));")
 .replace("function poly(h){",screen+"function poly(h){")
 .replace("if(sum[0]<0n||sum[0]>sum[1])","if(termCount!==sc||degree>sd)throw Error('screen mismatch');if(sum[0]<0n||sum[0]>sum[1])");
 // Only replace the prior whole numerator, retaining the original roster receipt for all other inputs.
 const prev160=JSON.parse(docs[3].split("```json\n")[1].split("\n```")[0]);
 const row=prev160.results.find(x=>x.r===20);
 row.upperNumerator=old.results.find(x=>x.r===20).upperNumerator;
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
      "priorUpper": "36340622291906185196534128320455742630451321220764281129150955924000",
      "upperNumerator": "36340622291906185196534128320455742630086928618873392432390902621600",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "gain": "364392601890888696760053302400",
      "lower25": "9531468367921018762553147",
      "details": [
        {
          "index": 246,
          "type": "5,3,3,3,3,2,1",
          "terms": 20,
          "degree": 89,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 2611,
          "integralDenominatorDigits": 2656
        },
        {
          "index": 274,
          "type": "6,5,2,2,2,2,1",
          "terms": 20,
          "degree": 97,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1561,
          "integralDenominatorDigits": 1607
        },
        {
          "index": 279,
          "type": "7,4,2,2,2,2,1",
          "terms": 20,
          "degree": 97,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1766,
          "integralDenominatorDigits": 1812
        },
        {
          "index": 317,
          "type": "5,4,4,3,3,1",
          "terms": 18,
          "degree": 104,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1885,
          "integralDenominatorDigits": 1926
        },
        {
          "index": 324,
          "type": "6,5,4,2,2,1",
          "terms": 12,
          "degree": 90,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 904,
          "integralDenominatorDigits": 944
        },
        {
          "index": 328,
          "type": "5,4,4,4,2,1",
          "terms": 4,
          "degree": 86,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1132,
          "integralDenominatorDigits": 1173
        },
        {
          "index": 329,
          "type": "6,4,3,3,3,1",
          "terms": 16,
          "degree": 89,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1800,
          "integralDenominatorDigits": 1842
        },
        {
          "index": 334,
          "type": "7,5,3,2,2,1",
          "terms": 12,
          "degree": 101,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 963,
          "integralDenominatorDigits": 1003
        },
        {
          "index": 340,
          "type": "5,5,3,3,3,1",
          "terms": 12,
          "degree": 91,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1993,
          "integralDenominatorDigits": 2033
        },
        {
          "index": 343,
          "type": "7,4,4,2,2,1",
          "terms": 12,
          "degree": 90,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 896,
          "integralDenominatorDigits": 936
        },
        {
          "index": 345,
          "type": "4,4,4,4,3,1",
          "terms": 5,
          "degree": 83,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1221,
          "integralDenominatorDigits": 1264
        },
        {
          "index": 346,
          "type": "6,6,3,2,2,1",
          "terms": 12,
          "degree": 101,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 960,
          "integralDenominatorDigits": 1001
        },
        {
          "index": 353,
          "type": "5,5,5,2,2,1",
          "terms": 8,
          "degree": 90,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 940,
          "integralDenominatorDigits": 978
        },
        {
          "index": 369,
          "type": "7,3,3,3,3,1",
          "terms": 5,
          "degree": 86,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1317,
          "integralDenominatorDigits": 1359
        },
        {
          "index": 380,
          "type": "9,4,2,2,2,1",
          "terms": 16,
          "degree": 94,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1234,
          "integralDenominatorDigits": 1273
        },
        {
          "index": 391,
          "type": "10,3,2,2,2,1",
          "terms": 16,
          "degree": 113,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 1442,
          "integralDenominatorDigits": 1481
        },
        {
          "index": 411,
          "type": "7,5,4,3,1",
          "terms": 2,
          "degree": 86,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "1450153386",
          "gain": "190442060082000057820769280000",
          "integralNumeratorDigits": 700,
          "integralDenominatorDigits": 721
        },
        {
          "index": 417,
          "type": "6,6,4,3,1",
          "terms": 3,
          "degree": 84,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "2242735654",
          "gain": "171808169671461307324564224000",
          "integralNumeratorDigits": 738,
          "integralDenominatorDigits": 758
        },
        {
          "index": 422,
          "type": "7,6,4,2,1",
          "terms": 5,
          "degree": 87,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 722,
          "integralDenominatorDigits": 753
        },
        {
          "index": 431,
          "type": "7,6,3,3,1",
          "terms": 12,
          "degree": 86,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 787,
          "integralDenominatorDigits": 820
        },
        {
          "index": 434,
          "type": "8,5,3,3,1",
          "terms": 4,
          "degree": 85,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 736,
          "integralDenominatorDigits": 769
        },
        {
          "index": 435,
          "type": "8,6,3,2,1",
          "terms": 8,
          "degree": 92,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 783,
          "integralDenominatorDigits": 814
        },
        {
          "index": 440,
          "type": "9,5,3,2,1",
          "terms": 8,
          "degree": 92,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 810,
          "integralDenominatorDigits": 841
        },
        {
          "index": 443,
          "type": "7,7,3,2,1",
          "terms": 8,
          "degree": 92,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 783,
          "integralDenominatorDigits": 814
        },
        {
          "index": 444,
          "type": "9,4,3,3,1",
          "terms": 4,
          "degree": 85,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "151",
          "gain": "2735947079401536000000",
          "integralNumeratorDigits": 682,
          "integralDenominatorDigits": 709
        },
        {
          "index": 446,
          "type": "9,4,4,2,1",
          "terms": 4,
          "degree": 87,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 761,
          "integralDenominatorDigits": 791
        },
        {
          "index": 451,
          "type": "10,4,3,2,1",
          "terms": 8,
          "degree": 92,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 782,
          "integralDenominatorDigits": 814
        },
        {
          "index": 456,
          "type": "8,7,2,2,1",
          "terms": 4,
          "degree": 91,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 689,
          "integralDenominatorDigits": 720
        },
        {
          "index": 460,
          "type": "9,6,2,2,1",
          "terms": 4,
          "degree": 91,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 798,
          "integralDenominatorDigits": 828
        },
        {
          "index": 467,
          "type": "10,5,2,2,1",
          "terms": 4,
          "degree": 91,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 652,
          "integralDenominatorDigits": 682
        },
        {
          "index": 471,
          "type": "10,3,3,3,1",
          "terms": 8,
          "degree": 86,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "1576",
          "gain": "3830325911162150400000",
          "integralNumeratorDigits": 780,
          "integralDenominatorDigits": 806
        },
        {
          "index": 473,
          "type": "11,3,3,2,1",
          "terms": 8,
          "degree": 97,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 765,
          "integralDenominatorDigits": 796
        },
        {
          "index": 475,
          "type": "11,4,2,2,1",
          "terms": 4,
          "degree": 91,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 771,
          "integralDenominatorDigits": 801
        },
        {
          "index": 484,
          "type": "12,3,2,2,1",
          "terms": 4,
          "degree": 91,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 681,
          "integralDenominatorDigits": 711
        },
        {
          "index": 510,
          "type": "13,2,2,2,1",
          "terms": 4,
          "degree": 95,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 754,
          "integralDenominatorDigits": 785
        },
        {
          "index": 532,
          "type": "11,5,3,1",
          "terms": 1,
          "degree": 85,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "6257303",
          "gain": "29644410617893316044800",
          "integralNumeratorDigits": 642,
          "integralDenominatorDigits": 665
        },
        {
          "index": 533,
          "type": "9,8,2,1",
          "terms": 4,
          "degree": 88,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "471396939",
          "gain": "2193396387346814528736000",
          "integralNumeratorDigits": 776,
          "integralDenominatorDigits": 797
        },
        {
          "index": 534,
          "type": "10,7,2,1",
          "terms": 4,
          "degree": 88,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "461289666",
          "gain": "1717094029544031213504000",
          "integralNumeratorDigits": 724,
          "integralDenominatorDigits": 745
        },
        {
          "index": 538,
          "type": "11,6,2,1",
          "terms": 4,
          "degree": 88,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "449277585",
          "gain": "1064242159121539619020800",
          "integralNumeratorDigits": 751,
          "integralDenominatorDigits": 772
        },
        {
          "index": 540,
          "type": "12,4,3,1",
          "terms": 1,
          "degree": 85,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "5705483",
          "gain": "11262551814197716032000",
          "integralNumeratorDigits": 744,
          "integralDenominatorDigits": 767
        },
        {
          "index": 542,
          "type": "12,5,2,1",
          "terms": 4,
          "degree": 88,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "448678578",
          "gain": "531411620057656789651200",
          "integralNumeratorDigits": 778,
          "integralDenominatorDigits": 799
        },
        {
          "index": 546,
          "type": "13,4,2,1",
          "terms": 4,
          "degree": 88,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "412251535",
          "gain": "187795268136214288704000",
          "integralNumeratorDigits": 690,
          "integralDenominatorDigits": 711
        },
        {
          "index": 548,
          "type": "13,3,3,1",
          "terms": 1,
          "degree": 86,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "10412846",
          "gain": "3162281370408578880000",
          "integralNumeratorDigits": 678,
          "integralDenominatorDigits": 700
        },
        {
          "index": 551,
          "type": "14,3,2,1",
          "terms": 4,
          "degree": 88,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "542158427",
          "gain": "70563567964779686016000",
          "integralNumeratorDigits": 717,
          "integralDenominatorDigits": 738
        },
        {
          "index": 567,
          "type": "15,2,2,1",
          "terms": 4,
          "degree": 92,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "655360043",
          "gain": "8529710255774549107200",
          "integralNumeratorDigits": 763,
          "integralDenominatorDigits": 784
        },
        {
          "index": 589,
          "type": "16,3,1",
          "terms": 1,
          "degree": 86,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "14550952789181554",
          "gain": "185671642951217335932930240",
          "integralNumeratorDigits": 737,
          "integralDenominatorDigits": 751
        },
        {
          "index": 591,
          "type": "17,2,1",
          "terms": 4,
          "degree": 89,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "866369924988541704",
          "gain": "1950876826216894404814772160",
          "integralNumeratorDigits": 797,
          "integralDenominatorDigits": 809
        }
      ]
    }
  ],
  "nonzero": 350,
  "pruned": 18572,
  "maxDegree": 113,
  "pointChecks": 849
}
```
