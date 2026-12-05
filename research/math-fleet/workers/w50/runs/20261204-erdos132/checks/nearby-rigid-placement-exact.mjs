// Independent integer replay of near-identity rotations and translations.
// All squared distances, rigid-motion parameters, and comparisons are exact.
const square = [[0n,0n],[1n,0n],[0n,1n],[1n,1n]];
const templates = Array.from({length:15}, (_,i) => square.filter((_,j) => ((i+1)>>j)&1));
const poses = [
  {x:1n,y:0n,q:1n,a:0n,b:0n,reflect:false},
  {x:0n,y:1n,q:1n,a:-2n,b:3n,reflect:true},
  {x:3n,y:4n,q:5n,a:2n,b:-3n,reflect:false},
  {x:5n,y:12n,q:13n,a:7n,b:-4n,reflect:true},
];
const thresholds = [10n,1000n,1000000n];
const sq = (x) => x*x;
const squared = (p,q) => sq(p[0]-q[0])+sq(p[1]-q[1]);

function check(A,B,g,h,k,l) {
  const eps2 = h*h;
  const u = k*k-1n;
  const v = 2n*k;
  const rot = k*k+1n;
  const speed = l*l;
  const scale = g.q*rot*speed;
  if (u*u+v*v!==rot*rot || g.x*g.x+g.y*g.y!==g.q*g.q) throw Error("unit phase");
  if (eps2*(sq(u-rot)+sq(v))>=rot*rot || eps2*(l*l+1n)>=speed*speed) return null;
  const fixed = A.map(([x,y]) => [x*scale,y*scale]);
  const moving = [];
  for(const [x,yRaw] of B) {
    const y = g.reflect ? -yRaw : yRaw;
    const X = g.q*g.a+g.x*x-g.y*y;
    const Y = g.q*g.b+g.y*x+g.x*y;
    const point = [speed*(u*X-v*Y)+g.q*rot*l,speed*(v*X+u*Y)+g.q*rot];
    const initial = [X*rot*speed,Y*rot*speed];
    if (squared(point,initial)*eps2>=scale*scale) return null;
    moving.push(point);
  }
  const S = fixed.concat(moving);
  const counts = new Map();
  for(let i=0;i<S.length;i++) for(let j=i+1;j<S.length;j++) {
    const d=squared(S[i],S[j]);
    if(d===0n) return null;
    counts.set(d,(counts.get(d)||0)+1);
  }
  const cross=new Set(fixed.flatMap(p=>moving.map(q=>squared(p,q))));
  if(cross.size!==A.length*B.length || [...cross].some(d=>counts.get(d)!==1)) return null;
  return cross.size;
}

function run() {
  let tested=0,found=0,crossLengths=0,trials=0,maxTrials=0,reflected=0;
  for(const A of templates) for(const B of templates) for(const g of poses) for(const h of thresholds) {
    tested++;
    let hits=null,used=0;
    for(let i=0n;i<=32n && hits===null;i++) for(let j=0n;j<=32n && hits===null;j++){
      used++;
      hits=check(A,B,g,h,64n*h+i,79n*h+j);
    }
    trials+=used;
    maxTrials=Math.max(maxTrials,used);
    if(hits===null) throw Error("no nearby placement within the search rectangle");
    crossLengths+=hits; found++;
    if(g.reflect) reflected++;
  }
  return {scope:"Independent rational-coordinate replay of the nearby rigid-placement statement",
    nonempty_templates:templates.length,ordered_template_pairs:templates.length**2,
    original_poses:poses.length,epsilon_denominators:thresholds.map(Number),
    tested,verified:found,reflected_placements:reflected,integer_parameter_trials:trials,
    largest_trials_per_configuration:maxTrials,distinct_multiplicity_one_cross_lengths:crossLengths,
    failures:tested-found,arithmetic:"BigInt over a common positive denominator; exact integer comparison for every squared distance, phase and strict movement bound"};
}
process.stdout.write(JSON.stringify(run(),null,2)+"\n");
