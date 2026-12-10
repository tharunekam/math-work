# Mesh-free exact physical gap-two integration: sparse nonzero count states

W67 lower strand; root IN_PROGRESS. Direct exact polynomial integration on the pinned large-fibre physical count formula. Keep q,p unchanged. Each class F is a product of rational affine nonblocking factors; F is identically zero if any cheaper child's selection probability is 1, and identically one if all nontrivial factors are absent. Prune branches requiring an identically zero factor before forming polynomial powers. Integrate remaining count-state products exactly via c_i/(i+1), clearing beta denominators. This uses full convolution, not the streaming/modular implementation. Structural degree can grossly overestimate surviving-state degree. Exact primitive evaluations at 0,1/3,1 independently checked. No full root proof or Lean verdict.

For r=14 replace the two old 64-bin candidates at indices 119,121, with independently reproduced U. For r=20 choose 15 previously uncredited indices beyond 159, based on sparse surviving states and low degree. New credit W[max(0,L_exact-U)-max(0,L_old-U)], with L_old=0 for new types; U is the same directed 16-bin independent-parent upper comparison. Earlier whole numerator and other occupancy credits pinned. The integration is exact rational, L rounded downward at scale 10^30. Receipt stores digit counts, but replay computes full fractions. No general speed/bit-complexity claim.

Pinned inputs in CLI order at 953a3d04359e76f8c4d12a7e86fd97669ce07713:
- occupancy-full-partition-harris.md (03861eff2baa73e4eb662049bc66e309ff0bbfe5)
- occupancy-gap-two-widened-coverage.md (5c291571dad7564ffe058880ae42c9167b064d98)
- occupancy-gap-two-new-roster-120.md (25ed511f97ea00a7d79eb671c6829c4625ddeeef)
- occupancy-gap-two-new-roster-160.md (0b28f379fe85c164a897eb01d0f3395f1a5fbe84)

```js
const replay=function(docs){
const receipt=d=>JSON.parse(d.split("```json\n")[1].split("\n```")[0]);
const input=JSON.parse(docs[0].split("\n").find(x=>x.startsWith("const input=")).slice(12,-1));
const prev120=receipt(docs[2]),prev160=receipt(docs[3]);
const prefix=docs[1].split("```js\n")[1].split(" let centralChecks")[0].replace("function replay(input,selected,gap,latest) {","");
const code=String.raw`
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},lcm=(a,b)=>a/gcd(a,b)*b;
const Z={c:[0n],q:1n},O={c:[1n],q:1n};
function times(a,b){let c=Array(a.c.length+b.c.length-1).fill(0n);for(let i=0;i<a.c.length;i++)if(a.c[i])for(let j=0;j<b.c.length;j++)if(b.c[j])c[i+j]+=a.c[i]*b.c[j];return {c,q:a.q*b.q}}
function power(a,n){let x=O;for(;n;n=Math.floor(n/2)){if(n%2)x=times(x,a);if(n>=2)a=times(a,a)}return x}
function complement(a){let c=a.c.map(x=>-x);c[0]+=a.q;return {c,q:a.q}}
function rat(n,d){let g=gcd(n,d);return [n/g,d/g]}
function addR([a,b],[c,d]){let g=gcd(b,d);return rat(a*(d/g)+c*(b/g),b*(d/g))}
function integral(a){let L=1n;for(let j=1;j<=a.c.length;j++)L=lcm(L,BigInt(j));return rat(a.c.reduce((s,x,i)=>s+x*(L/BigInt(i+1)),0n),a.q*L)}
let results=[],nonzero=0,pruned=0,maxDegree=0,pointChecks=0;
for(let row of input.filter(x=>x[1]===2)){
 const [r,g,q]=row,lit=row[7],old=prev160.results.find(x=>x.r===r),old120=prev120.results.find(x=>x.r===r),den=BigInt(q)**BigInt(r),rank=new Map(),cache=new Map();
 for(let a of parts(r)){if(a.length>q)continue;let t=key(a),W=w(a,r);rank.set(t,{a,t,w:W,W:W*labels(a,q),p:BigInt(lit[t])*S/P})}
 if([...rank.values()].reduce((v,a)=>v+a.W,0n)!==den)throw Error("mass");
 const get=(t,g)=>{let k=g+":"+t;if(!cache.has(k))cache.set(k,children(t,g));return cache.get(k)};
 const roster=[...rank.values()].filter(a=>a.p>0n).sort((a,b)=>a.W>b.W?-1:a.W<b.W?1:a.t<b.t?-1:1);
 const indices=r===14?[119,121]:[231,265,292,326,370,375,415,423,428,430,432,433,523,526,528];
 let gain=0n,details=[];
 for(let idx of indices){
  let a=roster[idx],A=[...a.a,...Array(q-a.a.length).fill(0)],{groups,singles,loops,pairs,all}=classes(A,get);
  function primitive(H){let fs=[];for(let [t,n] of H){let c=rank.get(t),p=c.p/(S/P);if(c.w<a.w&&p===P)return {zero:true,one:false,fs:[]};if(c.w<=a.w&&p>0n)fs.push({p,n:Number(n),equal:c.w===a.w})}return {zero:false,one:fs.length===0,fs}}
  const s=singles.map(primitive),l=loops.map(primitive),p=pairs.map(x=>x.map(primitive));
  function poly(h){if(h.zero)return Z;if(h.one)return O;if(h.poly)return h.poly;let v=O;for(let {p,n,equal} of h.fs)v=times(v,power({c:equal?[P,-p]:[P-p],q:P},n));h.poly=v;for(let [x,y]of [[0n,1n],[1n,3n],[1n,1n]]){let num=0n,d=1n;for(let i=v.c.length-1;i>=0;i--){num=num*x+v.c[i]*d;d*=y}let nn=1n,dd=1n;for(let {p,n,equal}of h.fs){nn*=(equal?P*y-p*x:P-p)**BigInt(n);dd*=(equal?P*y:P)**BigInt(n)}if(num*dd!==nn*v.q*d/y)throw Error("pointwise");pointChecks++}return v}
  function block(h){return h.zero?O:h.one?Z:complement(poly(h))}
  let counts=[],sum=[0n,1n],termCount=0,degree=0;
  // First enumerate only structurally nonzero count states; never form irrelevant high powers.
  function rec(i){if(i===groups.length){let f=O;for(let j=0;j<groups.length;j++){let m=groups[j].m,c=counts[j];if(c)f=times(f,power(poly(s[j]),c));if(m-c)f=times(f,power(block(s[j]),m-c));if(c)f=times(f,power(block(l[j]),c));if(c>1)f=times(f,power(block(p[j][j]),c*(c-1)/2));for(let k=0;k<j;k++)if(c*counts[k])f=times(f,power(block(p[j][k]),c*counts[k]));let b=bin(m,c);f={c:f.c.map(x=>x*b),q:f.q}}
    termCount++;nonzero++;degree=Math.max(degree,f.c.length-1);sum=addR(sum,integral(f));return}
   let m=groups[i].m;for(let c=0;c<=m;c++){if(c&&s[i].zero||m-c&&s[i].one||c&&l[i].one||c>1&&p[i][i].one||counts.slice(0,i).some((x,j)=>x*c&&p[i][j].one)){pruned++;continue}counts[i]=c;rec(i+1)}}rec(0);
  if(sum[0]<0n||sum[0]>sum[1])throw Error("integral range");maxDegree=Math.max(maxDegree,degree);
  let oldSum=0n;for(let j=0;j<16;j++){const f=c=>c.w<a.w?S-c.p:c.w===a.w?S-c.p*BigInt(j)/16n:S;function prob(H){let v=S;for(let [t,n0] of H){let c=rank.get(t),n=Number(n0-(t===a.t?1n:0n));v=v*pow(f(c),n,false)/S;if(!v)break}return v}let v=S;for(let [t,n] of all)v=ceil(v*pow(S-prob(get(t,2)),Number(n),true),S);oldSum+=v}
  const U=ceil(a.p*ceil(oldSum,16n),S),candidate=a.p*sum[0]/sum[1];
  let baseline=0n;if(r===14){let pin=(idx<120?old120:old).details.find(x=>x.index===idx);if(pin.type!==a.t||BigInt(pin.U)!==U)throw Error("baseline U mismatch");baseline=BigInt(pin.L64)}
  let oldCredit=baseline>U?baseline-U:0n,newCredit=candidate>U?candidate-U:0n;if(newCredit<oldCredit)throw Error("exact result below old certificate");
  let d=a.W*(newCredit-oldCredit);gain+=d;details.push({index:idx,type:a.t,terms:termCount,degree,U:String(U),oldCandidate:String(baseline),candidate:String(candidate),gain:String(d),integralNumeratorDigits:String(sum[0]).length,integralDenominatorDigits:String(sum[1]).length});
 }
 const upper=BigInt(old.upperNumerator)-gain,D=BigInt(old.upperDenominator);if(D!==den*S||upper<0n)throw Error("density denominator");
 results.push({r,g,q,priorUpper:old.upperNumerator,upperNumerator:String(upper),upperDenominator:String(D),gain:String(gain),lower25:String((D-upper)*10n**25n/D),details});
}
return {results,nonzero,pruned,maxDegree,pointChecks};`;
return Function("input","prev120","prev160",prefix+code)(input,prev120,prev160);
};
const fs=require('node:fs');
console.log(JSON.stringify(replay(process.argv.slice(2).map(p=>fs.readFileSync(p,'utf8'))),null,2));
```

## Executed receipt
```json
{
  "results": [
    {
      "r": 14,
      "g": 2,
      "q": 48,
      "priorUpper": "27882812567410541194648177682932039254622280762353440",
      "upperNumerator": "27882812567410541194647970007160068402793587756550048",
      "upperDenominator": "344649238497994142121984000000000000000000000000000000",
      "gain": "207675771970851828693005803392",
      "lower25": "9190980003642955412827221",
      "details": [
        {
          "index": 119,
          "type": "10,3,1",
          "terms": 1,
          "degree": 46,
          "U": "1",
          "oldCandidate": "113001049939413249882",
          "candidate": "167050656148864262335",
          "gain": "22458643943703921026363402112",
          "integralNumeratorDigits": 407,
          "integralDenominatorDigits": 416
        },
        {
          "index": 121,
          "type": "11,2,1",
          "terms": 4,
          "degree": 49,
          "U": "1",
          "oldCandidate": "3693598760935091253631",
          "candidate": "5328010904432771835471",
          "gain": "185217128027147907666642401280",
          "integralNumeratorDigits": 424,
          "integralDenominatorDigits": 432
        }
      ]
    },
    {
      "r": 20,
      "g": 2,
      "q": 88,
      "priorUpper": "36340622291906185196534128320455742632564132418659196403343154200800",
      "upperNumerator": "36340622291906185196534128320455742630451321220764281129150955924000",
      "upperDenominator": "775627936381895764407110123826159026176000000000000000000000000000000",
      "gain": "2112811197894915274192198276800",
      "lower25": "9531468367921018762553147",
      "details": [
        {
          "index": 231,
          "type": "7,2,2,2,2,2,2,1",
          "terms": 4,
          "degree": 104,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 837,
          "integralDenominatorDigits": 896
        },
        {
          "index": 265,
          "type": "4,3,3,3,3,3,1",
          "terms": 1,
          "degree": 86,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 731,
          "integralDenominatorDigits": 782
        },
        {
          "index": 292,
          "type": "8,3,2,2,2,2,1",
          "terms": 4,
          "degree": 97,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 777,
          "integralDenominatorDigits": 825
        },
        {
          "index": 326,
          "type": "9,2,2,2,2,2,1",
          "terms": 4,
          "degree": 101,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 851,
          "integralDenominatorDigits": 901
        },
        {
          "index": 370,
          "type": "7,6,2,2,2,1",
          "terms": 4,
          "degree": 94,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 736,
          "integralDenominatorDigits": 775
        },
        {
          "index": 375,
          "type": "8,5,2,2,2,1",
          "terms": 4,
          "degree": 94,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 793,
          "integralDenominatorDigits": 833
        },
        {
          "index": 415,
          "type": "6,5,5,3,1",
          "terms": 1,
          "degree": 84,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "2203414",
          "gain": "202554957765396655183564800",
          "integralNumeratorDigits": 634,
          "integralDenominatorDigits": 657
        },
        {
          "index": 423,
          "type": "11,2,2,2,2,1",
          "terms": 4,
          "degree": 98,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 862,
          "integralDenominatorDigits": 902
        },
        {
          "index": 428,
          "type": "8,5,4,2,1",
          "terms": 4,
          "degree": 87,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "0",
          "gain": "0",
          "integralNumeratorDigits": 705,
          "integralDenominatorDigits": 736
        },
        {
          "index": 430,
          "type": "6,6,5,2,1",
          "terms": 4,
          "degree": 87,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "43",
          "gain": "1930484259225723801600",
          "integralNumeratorDigits": 709,
          "integralDenominatorDigits": 737
        },
        {
          "index": 432,
          "type": "8,4,4,3,1",
          "terms": 1,
          "degree": 84,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "51477810362",
          "gain": "2112608473667461193701717440000",
          "integralNumeratorDigits": 714,
          "integralDenominatorDigits": 733
        },
        {
          "index": 433,
          "type": "7,5,5,2,1",
          "terms": 4,
          "degree": 87,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "40",
          "gain": "1536507879791902617600",
          "integralNumeratorDigits": 658,
          "integralDenominatorDigits": 686
        },
        {
          "index": 523,
          "type": "9,7,3,1",
          "terms": 1,
          "degree": 85,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "5846565",
          "gain": "72543717461832933888000",
          "integralNumeratorDigits": 693,
          "integralDenominatorDigits": 716
        },
        {
          "index": 526,
          "type": "10,6,3,1",
          "terms": 1,
          "degree": 85,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "6021038",
          "gain": "52295995540059003532800",
          "integralNumeratorDigits": 719,
          "integralDenominatorDigits": 742
        },
        {
          "index": 528,
          "type": "8,8,3,1",
          "terms": 1,
          "degree": 85,
          "U": "1",
          "oldCandidate": "0",
          "candidate": "5869080",
          "gain": "40962983542925733432000",
          "integralNumeratorDigits": 685,
          "integralDenominatorDigits": 708
        }
      ]
    }
  ],
  "nonzero": 47,
  "pruned": 2168,
  "maxDegree": 104,
  "pointChecks": 162
}
```
