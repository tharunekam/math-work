// Verify the two signed square roots and coordinate reconstruction as integer identities.
const pts=[];
for(let i=-3n;i<=3n;i++)for(let j=-3n;j<=3n;j++)pts.push([i,j]);
const sq=(a,b)=>(a[0]-b[0])**2n+(a[1]-b[1])**2n;
let frames=0,placements=0,collinear=0,negativeCross=0,vertical=0;
for(const a of pts)for(const b of pts){
  const D=sq(a,b);
  if(!D)continue;
  frames++;
  const [u,v]=[b[0]-a[0],b[1]-a[1]];
  if(!u)vertical++;
  if(v*v!==D-u*u)throw Error('anchor height');
  for(const x of pts){
    placements++;
    const p=x[0]-a[0],q=x[1]-a[1],P=sq(a,x),Q=sq(b,x);
    const h=(D+P-Q)/2n,j=u*q-v*p;
    if(2n*h!==D+P-Q||h!==u*p+v*q||j*j!==D*P-h*h)throw Error('polar and area identities');
    if(D*p!==u*h-v*j||D*q!==v*h+u*j)throw Error('reconstruction identity');
    if(j===0n)collinear++;
    if(j<0n)negativeCross++;
  }
}
const result={gridSide:7,frames,placements,collinear,negativeCross,vertical,failures:0};
console.log(JSON.stringify(result,null,2));