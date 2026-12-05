// Check the two field generators on collinear, noncollinear and singleton inputs.
// Integer numerators and a common denominator encode exact rational membership.
const points = [];
for (let x=-2n;x<=2n;x++) for (let y=-2n;y<=2n;y++) points.push([x,y]);
function sq(a,b) { return (a[0]-b[0])**2n+(a[1]-b[1])**2n; }
function orientation(a,b,c) { return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]); }
let configurations=0,collinear=0,pointsRecovered=0,syntheticChecks=0;
function check(I) {
  const n=I.length, freq=new Map();
  for (let i=0;i<n;i++) for(let j=0;j<i;j++){
    const k=sq(I[i],I[j]); freq.set(k,(freq.get(k)||0)+1);
  }
  const pop=[...freq.values()].filter(x=>x>n).length;
  if(2*pop>Math.max(0,n-1))throw Error('popular mass');
  configurations++;
  if(n<2){pointsRecovered+=n;return;}
  const [a,b]=I;
  let c=I.find(x=>orientation(a,b,x)!==0n), synthetic=!c;
  if(synthetic){collinear++;c=[a[0]-(b[1]-a[1]),a[1]+(b[0]-a[0])];}
  const den=2n*orientation(a,b,c), norm=x=>x[0]**2n+x[1]**2n;
  for(const x of I) {
    const s=sq(x,a)-sq(x,b)+norm(b)-norm(a);
    const t=(synthetic?-sq(a,b):sq(x,a)-sq(x,c))+norm(c)-norm(a);
    const u=s*(c[1]-a[1])-t*(b[1]-a[1]),v=t*(b[0]-a[0])-s*(c[0]-a[0]);
    if(u!==den*x[0]||v!==den*x[1])throw Error('field reconstruction');
    if(synthetic)syntheticChecks++;
    pointsRecovered++;
  }
}
function enumerate(chosen,at) {
  check(chosen);
  if(chosen.length===5)return;
  for(let i=at;i<points.length;i++)enumerate([...chosen,points[i]],i+1);
}
enumerate([],0);
const result={gridSide:5,maxSites:5,configurations,collinear,pointsRecovered,syntheticChecks,failures:0};
console.log(JSON.stringify(result,null,2));
