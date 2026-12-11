# Rational capacity-join residue optimizer (all ranks)

W67 lower strand. Root remains IN_PROGRESS. This develops the earlier capacity-join lemma, not a new claim of the classical join construction or a global optimum. It propagates the pinned repeated-fibre simplex and fixed-gap certificates to larger capacities, using unequal block masses and an exact finite residue optimizer.

## General theorem

Fix r>2. Suppose finitely many block capacities a_i>=r admit limiting missing-density bounds delta_i=n_i/d_i in (0,1]. A disjoint union of blocks with every mixed r-set present has clique capacity at most the sum of their capacities: any clique exceeding this sum meets some block in more than its capacity, which supplies a missing r-set. For rational scores w_i/S>0 satisfying n_i*w_i^(r-1)<=d_i*S^(r-1), choose each individual block mass proportional to its score. The total missing mass is at most sum_i delta_i*(w_i/sum_j w_j)^r <= (S/sum_j w_j)^(r-1). This follows by multiplying the score inequality by w_i and summing. Zero unused capacity can be represented by a slack type of capacity 1 and score 0, not a physical block. Approximate real masses by rational fibre sizes and take limits; here all selected masses are already rational. Thus for every integer q=k-1>=r with positive maximum score V(q) over multisets of total capacity <=q, d(k,r)>=1-(S/V(q))^(r-1). For arbitrary ranks with other certified block capacities the same theorem holds.

Choose a type of maximum score per capacity W/A. For each type (a,w) define nonnegative integer loss aW-Aw. On residues mod A take directed edges j -> j+a, labelled lexicographic cost (loss,a). Include slack (1,0), so all residues reachable. A minimum-cost walk from 0 to residue j can be chosen simple: removing any repeated-vertex cycle preserves its residue and either decreases loss or, if zero loss, decreases the strictly positive capacity. Hence each such walk uses at most A-1 edges. Let L_j and C_j be its loss and total capacity. For any exact total capacity q, every packing yields a walk of loss qW-A V <=? The identity is loss=qW-A*score, so loss>=L_j and score<=(qW-L_j)/A. If q>=C_j, append (q-C_j)/A copies of the best type; their loss is zero. Therefore equality holds for all q>=max_j C_j, in fact whenever q>=C_(q mod A). This is an exact optimizer for the rational-score join certificate, not for Turan density. Lexicographic Dijkstra is valid since each edge has nonnegative first coordinate and positive second coordinate; the finite residue graph gives eventual periodic increments V(q+A)=V(q)+W. Below threshold use ordinary integer dynamic programming.

## Exact instances

Use four block capacities r,r+1,r+2,r+3 for each r=14,20, with the previously certified exact missing numerators/denominators. Compute floor(S*delta^(-1/(r-1))) by exact integer binary search, verify both adjacent inequalities. Compare the resulting bound against the exact best repetition of any single one of these four input block types, allowing unused capacity. The comparison is restricted to this baseline, not all previously known constructions. Verify the residue formula against independent integer DP through q=2000. The receipt includes residue witnesses and concrete downward-rounded 12-decimal bounds.

Pinned inputs at cb1953c6bc89165c39518a5e7df1533afad375f2, CLI order:
- occupancy-joint-minimum-repair-receipt.json (1a73d5abe81b702adf771aa71a5169e4443a77a3)
- occupancy-gap-two-exact-physical-sparse.md (df44cbfea8443b8e9f6f3af126e90281550e865e)
- occupancy-gap-two-exact-physical-screened.md (0e25353ed97fd35704d9005e5bd143f9789146de)
- occupancy-selected-retention-harris.md (de11cd207946ddf745c90c23a35c9eb035f5f42d)

```js
const replay=function(docs) {
 const receipt=d=>JSON.parse(d.split("```json\n")[1].split("\n```")[0]);
 const simplex=JSON.parse(docs[0]),sparse=receipt(docs[1]),screen=receipt(docs[2]),later=receipt(docs[3]);
 const scale=10n**12n;
 let comparisons=0,rootChecks=0,dpChecks=0,strictMixed=0,results=[];
 for(const r of [14,20]){
  const e=r-1, pow=(a)=>a**BigInt(e);
  const pins=[simplex.results.find(x=>x.r===r),r===14?sparse.results.find(x=>x.r===r):screen.results[0],...later.results.filter(x=>x.r===r&&x.g>=3)];
  const types=[{a:1,w:0n,n:1n,d:1n}];
  for(let i=0;i<pins.length;i++){
   let n=BigInt(pins[i].upperNumerator),d=BigInt(pins[i].upperDenominator);
   let lo=scale,hi=scale;
   const ok=x=>n*pow(x)<=d*pow(scale);
   if(!ok(lo))throw Error("bad deficit");
   while(ok(hi))hi*=2n;
   while(hi-lo>1n){let mid=(hi+lo)/2n;if(ok(mid))lo=mid;else hi=mid}
   if(!ok(lo)||ok(lo+1n))throw Error("root rounding");rootChecks+=2;
   types.push({a:r+i,w:lo,n,d});
  }
  let best=types.reduce((a,b)=>a.w*BigInt(b.a)>=b.w*BigInt(a.a)?a:b),A=best.a,W=best.w;
  const loss=t=>BigInt(t.a)*W-BigInt(A)*t.w;
  const dist=Array(A).fill(null),used=Array(A).fill(false);dist[0]={loss:0n,cap:0,counts:types.map(()=>0)};
  const less=(a,b)=>b===null||a.loss<b.loss||a.loss===b.loss&&a.cap<b.cap;
  for(let z=0;z<A;z++){
   let j=-1;for(let i=0;i<A;i++)if(!used[i]&&dist[i]&&(j<0||less(dist[i],dist[j])))j=i;
   if(j<0)throw Error("unreachable");used[j]=true;
   for(let i=0;i<types.length;i++){
    let t=types[i],v=(j+t.a)%A,c={loss:dist[j].loss+loss(t),cap:dist[j].cap+t.a,counts:dist[j].counts.slice()};c.counts[i]++;
    if(less(c,dist[v]))dist[v]=c;
   }
  }
  let threshold=Math.max(...dist.map(x=>x.cap)),dp=[0n],choices=[-1],strict=0,examples=[];
  const check=(q)=>{const v=dist[q%A];return (BigInt(q)*W-v.loss)/BigInt(A)};
  for(let q=1;q<=2000;q++){
   let val=-1n,idx=-1;for(let i=0;i<types.length;i++){let t=types[i];if(t.a<=q&&dp[q-t.a]+t.w>val){val=dp[q-t.a]+t.w;idx=i}}dp.push(val);choices.push(idx);
   if(q>=threshold){if(check(q)!==val)throw Error("periodic recurrence");dpChecks++}
   if(q<r||val===0n)continue;
   let exactBest=null;
   for(let t of types.slice(1)){let m=Math.floor(q/t.a);if(!m)continue;const n=t.n,d=t.d*pow(BigInt(m));if(!exactBest||n*exactBest.d<exactBest.n*d)exactBest={n,d}}
   const missingN=pow(scale),missingD=pow(val);
   if(exactBest){comparisons++;if(missingN*exactBest.d<exactBest.n*missingD){strict++;strictMixed++}}
   if([2*r+1,2*r+2,2*r+3,2*r+4,3*r+5,100,1000].includes(q)){
    let c=types.map(()=>0),x=q;while(x){let i=choices[x];c[i]++;x-=types[i].a}
    examples.push({k:q+1,capacity:q,counts:c,lower12:String((missingD-missingN)*10n**12n/missingD),strictVersusSingle:!!exactBest&&missingN*exactBest.d<exactBest.n*missingD})
   }
  }
  results.push({r,bestCapacity:A,bestScore:String(W),threshold,types:types.map(t=>({capacity:t.a,score:String(t.w),deficitNumerator:String(t.n),deficitDenominator:String(t.d)})),residues:dist.map(x=>({loss:String(x.loss),capacity:x.cap,counts:x.counts})),strictMixed:strict,examples});
 }
 return {scale:String(scale),rootChecks,dpChecks,comparisons,strictMixed,results};
};
const fs=require("node:fs");
console.log(JSON.stringify(replay(process.argv.slice(2).map(p=>fs.readFileSync(p,"utf8"))),null,2));
```

## Executed receipt
```json
{
  "scale": "1000000000000",
  "rootChecks": 16,
  "dpChecks": 3842,
  "comparisons": 3968,
  "strictMixed": 2376,
  "results": [
    {
      "r": 14,
      "bestCapacity": 17,
      "bestScore": "1467534400235",
      "threshold": 58,
      "types": [
        {
          "capacity": 1,
          "score": "0",
          "deficitNumerator": "1",
          "deficitDenominator": "1"
        },
        {
          "capacity": 14,
          "score": "1099977758088",
          "deficitNumerator": "48293981437016002908486746356563967194035943150",
          "deficitDenominator": "166680102383370240000000000000000000000000000000"
        },
        {
          "capacity": 15,
          "score": "1213397607085",
          "deficitNumerator": "27882812567410541194647970007160068402793587756550048",
          "deficitDenominator": "344649238497994142121984000000000000000000000000000000"
        },
        {
          "capacity": 16,
          "score": "1336603900135",
          "deficitNumerator": "17041558302545296557284886266749931084667787706691658272640",
          "deficitDenominator": "740533512646847684000786415616000000000000000000000000000000"
        },
        {
          "capacity": 17,
          "score": "1467534400235",
          "deficitNumerator": "11257115340204017955124944964238889786022394945572545257088",
          "deficitDenominator": "1648446623609512543951043690496000000000000000000000000000000"
        }
      ],
      "residues": [
        {
          "loss": "0",
          "capacity": 0,
          "counts": [
            0,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "1467534400235",
          "capacity": 1,
          "counts": [
            1,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "2935068800470",
          "capacity": 2,
          "counts": [
            2,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "4402603200705",
          "capacity": 3,
          "counts": [
            3,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "5870137600940",
          "capacity": 4,
          "counts": [
            4,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "7337672001175",
          "capacity": 5,
          "counts": [
            5,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "6922835830462",
          "capacity": 57,
          "counts": [
            0,
            3,
            1,
            0,
            0
          ]
        },
        {
          "loss": "6295863248847",
          "capacity": 58,
          "counts": [
            0,
            3,
            0,
            1,
            0
          ]
        },
        {
          "loss": "5537579147382",
          "capacity": 42,
          "counts": [
            0,
            3,
            0,
            0,
            0
          ]
        },
        {
          "loss": "5076976114668",
          "capacity": 43,
          "counts": [
            0,
            2,
            1,
            0,
            0
          ]
        },
        {
          "loss": "4450003533053",
          "capacity": 44,
          "counts": [
            0,
            2,
            0,
            1,
            0
          ]
        },
        {
          "loss": "3691719431588",
          "capacity": 28,
          "counts": [
            0,
            2,
            0,
            0,
            0
          ]
        },
        {
          "loss": "3231116398874",
          "capacity": 29,
          "counts": [
            0,
            1,
            1,
            0,
            0
          ]
        },
        {
          "loss": "2604143817259",
          "capacity": 30,
          "counts": [
            0,
            1,
            0,
            1,
            0
          ]
        },
        {
          "loss": "1845859715794",
          "capacity": 14,
          "counts": [
            0,
            1,
            0,
            0,
            0
          ]
        },
        {
          "loss": "1385256683080",
          "capacity": 15,
          "counts": [
            0,
            0,
            1,
            0,
            0
          ]
        },
        {
          "loss": "758284101465",
          "capacity": 16,
          "counts": [
            0,
            0,
            0,
            1,
            0
          ]
        }
      ],
      "strictMixed": 1273,
      "examples": [
        {
          "k": 30,
          "capacity": 29,
          "counts": [
            0,
            1,
            1,
            0,
            0
          ],
          "lower12": "999981600729",
          "strictVersusSingle": true
        },
        {
          "k": 31,
          "capacity": 30,
          "counts": [
            0,
            1,
            0,
            1,
            0
          ],
          "lower12": "999990627674",
          "strictVersusSingle": true
        },
        {
          "k": 32,
          "capacity": 31,
          "counts": [
            0,
            1,
            0,
            0,
            1
          ],
          "lower12": "999995253894",
          "strictVersusSingle": true
        },
        {
          "k": 33,
          "capacity": 32,
          "counts": [
            0,
            0,
            1,
            0,
            1
          ],
          "lower12": "999997294269",
          "strictVersusSingle": true
        },
        {
          "k": 48,
          "capacity": 47,
          "counts": [
            0,
            1,
            0,
            1,
            1
          ],
          "lower12": "999999979572",
          "strictVersusSingle": true
        },
        {
          "k": 101,
          "capacity": 100,
          "counts": [
            0,
            0,
            1,
            0,
            5
          ],
          "lower12": "999999999999",
          "strictVersusSingle": true
        },
        {
          "k": 1001,
          "capacity": 1000,
          "counts": [
            0,
            1,
            0,
            0,
            58
          ],
          "lower12": "999999999999",
          "strictVersusSingle": true
        }
      ]
    },
    {
      "r": 20,
      "bestCapacity": 23,
      "bestScore": "1382290203420",
      "threshold": 102,
      "types": [
        {
          "capacity": 1,
          "score": "0",
          "deficitNumerator": "1",
          "deficitDenominator": "1"
        },
        {
          "capacity": 20,
          "score": "1078664447098",
          "deficitNumerator": "522370064836342083419368630180619983803423344885912312520",
          "deficitDenominator": "2202009600000000000000000000000000000000000000000000000000"
        },
        {
          "capacity": 21,
          "score": "1174792349498",
          "deficitNumerator": "36340622291906185196534128320455742630086928618873392432390902621600",
          "deficitDenominator": "775627936381895764407110123826159026176000000000000000000000000000000"
        },
        {
          "capacity": 22,
          "score": "1277226610522",
          "deficitNumerator": "18934997500335349339247339937728305843456189934925646903416874856425385440",
          "deficitDenominator": "1978592963202085590291836779089567104867762176000000000000000000000000000000"
        },
        {
          "capacity": 23,
          "score": "1382290203420",
          "deficitNumerator": "9877321779106059873500431056180617761888249928648180087958833181919879680",
          "deficitDenominator": "4634731441075338416738293031299172154501758976000000000000000000000000000000"
        }
      ],
      "residues": [
        {
          "loss": "0",
          "capacity": 0,
          "counts": [
            0,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "1382290203420",
          "capacity": 1,
          "counts": [
            1,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "2764580406840",
          "capacity": 2,
          "counts": [
            2,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "4146870610260",
          "capacity": 3,
          "counts": [
            3,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "5529160813680",
          "capacity": 4,
          "counts": [
            4,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "6911451017100",
          "capacity": 5,
          "counts": [
            5,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "8293741220520",
          "capacity": 6,
          "counts": [
            6,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "9676031423940",
          "capacity": 7,
          "counts": [
            7,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "11058321627360",
          "capacity": 8,
          "counts": [
            8,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "12440611830780",
          "capacity": 9,
          "counts": [
            9,
            0,
            0,
            0,
            0
          ]
        },
        {
          "loss": "12380259573818",
          "capacity": 102,
          "counts": [
            0,
            4,
            0,
            1,
            0
          ]
        },
        {
          "loss": "11346087140584",
          "capacity": 80,
          "counts": [
            0,
            4,
            0,
            0,
            0
          ]
        },
        {
          "loss": "10517435588804",
          "capacity": 81,
          "counts": [
            0,
            3,
            1,
            0,
            0
          ]
        },
        {
          "loss": "9543737788672",
          "capacity": 82,
          "counts": [
            0,
            3,
            0,
            1,
            0
          ]
        },
        {
          "loss": "8509565355438",
          "capacity": 60,
          "counts": [
            0,
            3,
            0,
            0,
            0
          ]
        },
        {
          "loss": "7680913803658",
          "capacity": 61,
          "counts": [
            0,
            2,
            1,
            0,
            0
          ]
        },
        {
          "loss": "6707216003526",
          "capacity": 62,
          "counts": [
            0,
            2,
            0,
            1,
            0
          ]
        },
        {
          "loss": "5673043570292",
          "capacity": 40,
          "counts": [
            0,
            2,
            0,
            0,
            0
          ]
        },
        {
          "loss": "4844392018512",
          "capacity": 41,
          "counts": [
            0,
            1,
            1,
            0,
            0
          ]
        },
        {
          "loss": "3870694218380",
          "capacity": 42,
          "counts": [
            0,
            1,
            0,
            1,
            0
          ]
        },
        {
          "loss": "2836521785146",
          "capacity": 20,
          "counts": [
            0,
            1,
            0,
            0,
            0
          ]
        },
        {
          "loss": "2007870233366",
          "capacity": 21,
          "counts": [
            0,
            0,
            1,
            0,
            0
          ]
        },
        {
          "loss": "1034172433234",
          "capacity": 22,
          "counts": [
            0,
            0,
            0,
            1,
            0
          ]
        }
      ],
      "strictMixed": 1103,
      "examples": [
        {
          "k": 42,
          "capacity": 41,
          "counts": [
            0,
            1,
            1,
            0,
            0
          ],
          "lower12": "999999802364",
          "strictVersusSingle": true
        },
        {
          "k": 43,
          "capacity": 42,
          "counts": [
            0,
            1,
            0,
            1,
            0
          ],
          "lower12": "999999915071",
          "strictVersusSingle": true
        },
        {
          "k": 44,
          "capacity": 43,
          "counts": [
            0,
            1,
            0,
            0,
            1
          ],
          "lower12": "999999962929",
          "strictVersusSingle": true
        },
        {
          "k": 45,
          "capacity": 44,
          "counts": [
            0,
            0,
            1,
            0,
            1
          ],
          "lower12": "999999982100",
          "strictVersusSingle": true
        },
        {
          "k": 66,
          "capacity": 65,
          "counts": [
            0,
            1,
            0,
            1,
            1
          ],
          "lower12": "999999999986",
          "strictVersusSingle": true
        },
        {
          "k": 101,
          "capacity": 100,
          "counts": [
            8,
            0,
            0,
            0,
            4
          ],
          "lower12": "999999999999",
          "strictVersusSingle": false
        },
        {
          "k": 1001,
          "capacity": 1000,
          "counts": [
            0,
            4,
            0,
            0,
            40
          ],
          "lower12": "999999999999",
          "strictVersusSingle": true
        }
      ]
    }
  ]
}
```
