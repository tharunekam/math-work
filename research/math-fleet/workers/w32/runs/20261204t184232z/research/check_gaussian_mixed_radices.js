"use strict";
// The analytic tail covers N(c) >= 174. Unit associates of c define the same ideal.
const A=[[-5,-3],[-5,-1],[-4,-4],[-4,-2],[-4,0],[-3,-3],[-3,-1],[-3,1],[-2,-4],[-2,-2],[-2,0],[-1,-3],[-1,-1],[-1,1],[0,-2],[0,0]];
const B=[[-5,-2],[-5,0],[-4,-3],[-4,-1],[-4,1],[-3,-4],[-3,-2],[-3,0],[-2,-3],[-2,-1],[-2,1],[-1,-4],[-1,-2],[-1,0],[0,-3],[0,-1]];
function norm([x,y]) { return x*x+y*y; }
function add([x,y],[u,v]) { return [x+u,y+v]; }
function mul([x,y],[u,v]) { return [x*u-y*v,x*v+y*u]; }
function residueKey([x,y],[a,b]) {
  const n=a*a+b*b;
  const mod=t => (t%n+n)%n;
  // The two numerators of z / (a+bi). Equal residues mean their difference
  // has both coordinates integral after division by a+bi.
  return mod(x*a+y*b)*n+mod(y*a-x*b);
}
function unique(points) {
  const values=new Map();
  for(const z of points)values.set(z.join(","),z);
  return [...values.values()];
}
function digitSum(points,b) {
  const sums=[];
  for(const u of points)for(const v of points)sums.push(add(u,mul(b,v)));
  return unique(sums);
}
function run() {
  const allDifferences=[];
  for(const a of A)for(const b of B)allDifferences.push([a[0]-b[0],a[1]-b[1]]);
  const U=unique(allDifferences);
  const small=[];
  for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++){
    const n=norm([x,y]);if(n>=2&&n<=29)small.push([x,y]);
  }
  const large=[];
  for(let x=0;x<=13;x++)for(let y=0;y<=x;y++){
    const n=norm([x,y]);if(n<30||n>173)continue;
    large.push([x,y]);
    if(y!==0&&y!==x)large.push([x,-y]);
  }
  const exceptions=[],sharpBySmallNorm=new Map();
  let pairs=0,positive=0;
  for(const b of small){
    const pointDigits=digitSum(A,b),differenceDigits=digitSum(U,b);
    for(const c of large){
      const modulus=mul(mul(b,c),[1,1]);
      const classes=new Set(differenceDigits.map(z=>residueKey(z,modulus))).size;
      const row={b,c,normB:norm(b),normC:norm(c),pointDigits:pointDigits.length,
                 differenceDigits:differenceDigits.length,distinctClasses:classes};
      pairs++;
      if(classes<=pointDigits.length)exceptions.push(row);else positive++;
      const old=sharpBySmallNorm.get(row.normB);
      if(!old||row.distinctClasses*old.pointDigits<old.distinctClasses*row.pointDigits)
        sharpBySmallNorm.set(row.normB,row);
    }
  }
  for(const row of exceptions){
    if(row.normB!==2||![32,34,36].includes(row.normC))throw Error("Unexpected exception");
  }
  if(exceptions.length!==16)throw Error("Missing exceptional orientation");
  return {status:"COMPLETE_ALL_PERIOD_TWO_PARAMETERS_AFTER_ANALYTIC_TAIL",
          smallRadices:small.length,largeIdealRepresentatives:large.length,checkedPairs:pairs,
          strictExpansionCases:positive,exceptions,
          worstRatioBySmallNorm:[...sharpBySmallNorm.values()].sort((u,v)=>u.normB-v.normB)};
}
if(typeof module!=="undefined"&&typeof require!=="undefined"&&require.main===module)
 process.stdout.write(JSON.stringify(run(),null,2)+"\n");
