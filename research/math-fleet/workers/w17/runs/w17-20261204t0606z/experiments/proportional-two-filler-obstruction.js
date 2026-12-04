
function verifyTwoFillerObstruction() {
  const a = [17,18,36,18,33,20,13,82,32,33,43,32,33,44,23,23];
  const S = a.reduce((s,x) => s+x, 0);
  function adj(i,j) {
    if (i<8 && j<8) return [3,4,5].includes((j-i+8)%8);
    if (i<8 && j>=8) return (i<3 ? [0,3] : i<6 ? [1,4] : [2,5]).includes(j-8);
    if (i>=8 && j<8) return adj(j,i);
    const t=i-8,u=j-8;
    if (t<6 && u<6) return (t+1)%6===u || (u+1)%6===t;
    if (t===6) return [0,2,4,7].includes(u);
    if (t===7) return [1,3,5,6].includes(u);
    return adj(j,i);
  }
  const N = Array.from({length:16},(_,i) => Array.from({length:16},(_,j) => adj(i,j)?(1<<j):0).reduce((s,x)=>s|x,0));
  const edges=[];
  for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if(adj(i,j))edges.push([i,j]);
  const independent = new Uint8Array(65536); independent[0]=1;
  const masks=[0], maximal=[];
  for(let m=1;m<65536;m++){
    const bit=m&-m,i=31-Math.clz32(bit),rest=m^bit;
    if(independent[rest] && !(rest & N[i])){independent[m]=1;masks.push(m);}
  }
  for(const m of masks)if(!Array.from({length:16},(_,i)=>i).some(i=>!(m>>i&1)&&!(m&N[i])))maximal.push(m);
  const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
  const mass=m=>a.reduce((s,x,i)=>s+((m>>i&1)?x:0),0);
  const cross=(I,J)=>edges.reduce((s,[u,v])=>s+((((I>>u&1)&&(J>>v&1))||((J>>u&1)&&(I>>v&1)))?a[u]*a[v]:0),0);
  let familyCount=0, feasible=0, best=null;
  const rows=[];
  for(const I of maximal)for(const J of masks){
    if(!J||(I&J)||pop(J)>2)continue;
    familyCount++;
    const X=mass(I),Y=mass(J);
    if(2*X>S||2*(X+Y)<S||Y===0)continue;
    feasible++;
    const C=cross(I,J),num=BigInt(S-2*X)*BigInt(C),den=BigInt(S)*BigInt(S)*BigInt(Y);
    const gap=25n*num-den;
    if(gap<=0n)throw new Error("Not an obstruction at "+I+","+J);
    if(!best||num*best.den<best.num*den)best={I,J,X,Y,C,num,den,gap};
    rows.push({I,J,X,Y,C,numerator:num.toString(),denominator:den.toString(),gap:gap.toString()});
  }
  const gcd=(a,b)=>{while(b){let r=a%b;a=b;b=r;}return a;};
  const g=gcd(best.num,best.den);
  const alpha=Math.max(...maximal.map(mass));
  if(!(5*alpha<2*S && 2*mass(255)<=S && mass(38144)<=mass(27136)))throw new Error("Hypothesis failure");
  const wholeQ=2*edges.reduce((s,[i,j])=>s+a[i]*a[j],0);
  const WI=4739,WJ=18496,WX=mass(WI),WY=mass(WJ),WC=cross(WI,WJ);
  const Wnum=BigInt(S-2*WX)*BigInt(WC),Wden=BigInt(S)*BigInt(S)*BigInt(WY);
  if(!independent[WI]||!independent[WJ]||(WI&WJ)||2*(WX+WY)<S||25n*Wnum>Wden)throw new Error("Three-filler rescue failed");
  const unrestrictedProportionalWitness={I:WI,J:WJ,X:WX,Y:WY,C:WC,numerator:Wnum.toString(),denominator:Wden.toString(),fillerCount:pop(WJ)};
  return {
    unrestrictedProportionalWitness,
    statement:"Obstruction only to proportional fills from an inclusion-maximal independent base and an independent filler of size at most two; not an H1 counterexample.",
    indexing:"0..7 core, 8..15 outer, in canonical Vega2 order",
    a,S,edgeCount:edges.length,independentCount:masks.length,maximalCount:maximal.length,
    familyCount,feasible,core:mass(255),outerA:mass(38144),outerB:mass(27136),
    alpha,wholeQ,wholeQDenominator:S*S,positivePairNumerators:[a[8]+a[9],a[11]+a[12],a[9]+a[14],a[12]+a[15]],
    minimum:{I:best.I,J:best.J,X:best.X,Y:best.Y,C:best.C,
      numerator:best.num.toString(),denominator:best.den.toString(),
      reducedNumerator:(best.num/g).toString(),reducedDenominator:(best.den/g).toString(),
      decimal:Number(best.num)/Number(best.den)},
    allCandidateGapsPositive:true,rows
  };
}

if (typeof module !== 'undefined') module.exports = { verifyTwoFillerObstruction };
if (typeof require !== 'undefined' && require.main === module) console.log(JSON.stringify(verifyTwoFillerObstruction(), null, 2));
