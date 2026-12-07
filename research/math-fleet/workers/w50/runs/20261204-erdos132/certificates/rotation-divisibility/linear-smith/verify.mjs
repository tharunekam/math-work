// Independent finite replay of the only additive step in the linear Smith bound.
function popcount(v){let n=0;while(v){v&=v-1;n++;}return n;}
function census(factors){const N=factors.reduce((a,b)=>a*b,1),full=(1<<N)-1;
 const encode=(a,b,minus)=>{let z=0,p=1;for(const m of factors){z+=p*((a%m+(minus?m-b%m:b%m))%m);a=Math.floor(a/m);b=Math.floor(b/m);p*=m;}return z;};
 const add=Array.from({length:N},(_,a)=>Array.from({length:N},(_,b)=>encode(a,b,false)));
 const sub=Array.from({length:N},(_,a)=>Array.from({length:N},(_,b)=>encode(a,b,true)));
 const diff=S=>{let D=0;for(let a=0;a<N;a++)if(S&(1<<a))for(let b=0;b<N;b++)if(S&(1<<b))D|=1<<sub[a][b];return D;};
 const shift=(S,x)=>{let r=0;for(let y=0;y<N;y++)if(S&(1<<y))r|=1<<add[x][y];return r;};
 let tested=0,spanning=0,fullDifference=0,properDifference=0;
 for(let S=1;S<=full;S+=2){++tested;const D=diff(S);if(D===full){spanning++;fullDifference++;continue;}
    let gen=D;for(;;){const next=diff(gen);if(next===gen)break;gen=next;}if(gen!==full)continue;
    ++spanning;++properDifference;let H=0,SH=0;
    for(let x=0;x<N;x++)if(shift(D,x)===D){H++;SH|=shift(S,x);}
    const hq=popcount(SH)/H,dq=popcount(D)/H;
    if(!Number.isInteger(hq)||!Number.isInteger(dq)||hq<2||dq<2*hq-1)throw Error("aperiodic quotient failure");
 }
 return {factors,tested,spanning,fullDifference,properDifferenceRuledOutByQuotient:properDifference};}
function determinant3(a,b,c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);}
function gcd(a,b){return b?gcd(b,a%b):a;}
function rhombus(){// tips 0,1 of the unit diamond. The other five edges have length 1.
 const unit=[[0,2],[0,3],[1,2],[1,3],[2,3]];
 const inc=unit.map(([i,j])=>[1,2,3].map(k=>Number(k===i)-Number(k===j)));
 const h={};for(let s=0;s<16;s++){const A=inc.slice(1).map((r,i)=>r.map((v,j)=>v-((s>>i)&1?1:-1)*inc[0][j]));
   let o=0;for(let i=0;i<4;i++){const q=A.filter((_,j)=>j!==i);o=gcd(o,Math.abs(determinant3(...q)));}
   h[o]=(h[o]||0)+1;if(o!==1&&o!==3)throw Error("unexpected diamond order");}
 if(!h[3])throw Error("missed sharp instance");return h;}
const result={scope:"All centered subsets of selected odd groups; tests aperiodic quotient obstruction. Separately exhausts every signed presentation of the actual four-site unit rhombus.",tables:[[3],[5],[7],[9],[3,3],[11],[13],[15],[17],[19]].map(census),physicalUnitDiamondSmithOrderCases:rhombus()};
console.log(JSON.stringify(result,null,2));