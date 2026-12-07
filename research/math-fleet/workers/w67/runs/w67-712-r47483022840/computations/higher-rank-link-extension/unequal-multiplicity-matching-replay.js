// Exact integer regression for unequal-multiplicity companion matching.
function subsets(a,k){if(k===0)return [[]];if(k>a.length)return [];let o=[];for(let i=0;i<=a.length-k;i++)for(const s of subsets(a.slice(i+1),k-1))o.push([a[i],...s]);return o}
function countMatching(W,d){const m=W.length,n=W[0]?.length||0;function go(i,k,used){if(k===0)return 1;if(m-i<k)return 0;let s=go(i+1,k,used);for(let j=0;j<n;j++)if(!used.has(j)&&W[i][j]){used.add(j);s+=W[i][j]*go(i+1,k-1,used);used.delete(j)}return s}return go(0,d,new Set())}
function test(){let cases=0,subsetChecks=0;for(let m=1;m<=4;m++)for(let n=1;n<=4;n++)for(let seed=0;seed<9;seed++){let pairs=Array.from({length:8},(_,i)=>[(i*i+seed*i+seed)%m,(i*3+seed*i*i+1)%n]);for(let a=-1;a<m;a++)for(let b=-1;b<n;b++){let W=Array.from({length:m},()=>Array(n).fill(0));for(let [x,y] of pairs)if(x!==a&&y!==b)W[x][y]++;for(let d=0;d<=Math.min(m,n);d++){let direct=0;for(let C of subsets(pairs.map((_,i)=>i),d)){subsetChecks++;let x=C.map(i=>pairs[i][0]),y=C.map(i=>pairs[i][1]);if(!x.includes(a)&&!y.includes(b)&&new Set(x).size===d&&new Set(y).size===d)direct++}if(direct!==countMatching(W,d))throw Error("matching disagreement");cases++}}}
const row=[[null,0,1],[0,null,1],[1,0,null]], Pa=[[0,1,2],[3,4,5]], Pb=[[0,1],[3,4]];
let byOrientation=[],sum=0,physicalChecks=0;
// Label sets (3 distinct of 3, 2 distinct of 2) are unique; explicitly enumerate unordered clone sets at t=6.
// Each physical vertex carries the product labels (a mod 3,b mod 2).
let t=6, labels=Array.from({length:t},(_,i)=>[i%3,i%2]), V=labels.map((_,i)=>i);
for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){let legal=0, outside=0, inside=0, A=Pa[row[i][j]],B=Pb[row[j][i]];for(let I of subsets(V,2))for(let J of subsets(V,3)){for(let x=0;x<8;x++)for(let z=0;z<t;z++){physicalChecks++;if(new Set(I.map(v=>labels[v][1])).size!==2||new Set(J.map(v=>labels[v][0])).size!==3)continue;if(x===7){legal++;inside++;}else if(!A.includes(x)&&!B.includes(x)){legal++;outside++;}}}let count=(row[i][j]===row[j][i]?5:3);if(legal*108!==count*t**6)throw Error("physical formula disagreement");sum+=count;byOrientation.push({i,j,legal,outside,inside,coefficientNumerator:count});}
if(sum!==26)throw Error("wrong group sum");
const bonus=720*3*sum/108;if(bonus!==520)throw Error("wrong bonus");
return {matchingCases:cases,explicitSubsetChecks:subsetChecks,physicalChecks,byOrientation,groupCoefficientNumerator:sum,groupCoefficientDenominator:108,limitingNumeratorBonus:bonus,newNumerator:548160+bonus,denominator:999990};}
test();
