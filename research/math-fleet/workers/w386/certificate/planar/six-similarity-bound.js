"use strict";
// One seed is given in increasing x order. All arithmetic in this certificate
// stays inside the exact integer range, checked at every determinant.
const seed = [[0,10],[4,0],[8,11],[11,53],[14,12],[16,1],[18,13],[20,2],
 [46,3],[54,4],[66,5],[164,6],[174,7],[186,8],[204,9]];
function assert(x,msg){if(!x)throw new Error(msg);}
function area(a,b,c){
  const d=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
  assert(Number.isSafeInteger(d),"integer precision");
  return d;
}
function comb(n,k) {
  const rows=[];
  function go(row,start) {
    if(row.length===k){rows.push(row.slice());return;}
    for(let i=start;i<=n-k+row.length;i++){row.push(i);go(row,i+1);row.pop();}
  }
  go([],0);return rows;
}
const pairs=comb(15,2),five=comb(15,5),six=comb(15,6);
function hullSize(points) {
  function chain(row){const s=[];for(const x of row){
    while(s.length>=2&&area(s[s.length-2],s[s.length-1],x)<=0)s.pop();
    s.push(x);
  }return s.length;}
  return chain(points)+chain(points.slice().reverse())-2;
}
function analyze(X) {
  const pos=(i,j,k)=>area(X[i],X[j],X[k])>0;
  let hasCap=false;
  for(const [a,b,c,d,e] of five){
    const p=pos(a,b,c),q=pos(b,c,d),r=pos(c,d,e);
    if(p&&q&&r)return null;
    if(!p&&!q&&!r)hasCap=true;
  }
  if(!hasCap)return null;
  const turns=Array.from({length:13},(_,a)=>pos(a,a+1,a+2));
  return turns;
}
function demands(k,d) {
  return [[2,k===3],[5,false],[6,true],[7,true],[8,false],[11,k!==1]]
    .filter(([a])=>d<a||d>a+2).map(([a,t])=>[a-(d<a?1:0),t]);
}
function coverage(turns) {
  const labels=[];let mask=0n;
  for(let k=1;k<=3;k++)for(let d=0;d<16;d++){
    if(demands(k,d).every(([a,t])=>turns[a]===t)){
      const id=(k-1)*16+d;labels.push(id);mask|=1n<<BigInt(id);
    }
  }
  return {mask,labels};
}
function gcd(x,y){return y?gcd(y,x%y):x;}
function candidateDirections() {
  const slopes=new Map();
  for(const [i,j] of pairs){
    const p=seed[i][1]-seed[j][1],q=seed[j][0]-seed[i][0],g=gcd(Math.abs(p),q);
    slopes.set(p/g+"/"+q/g,[p/g,q/g]);
  }
  const xs=[...slopes.values()].sort(([a,b],[c,d])=>a*d-c*b);
  const directions=[[1,0],[Math.floor(xs[0][0]/xs[0][1])-1,1]];
  for(let i=1;i<xs.length;i++){
    const [a,b]=xs[i-1],[c,d]=xs[i];
    let choice=[a+c,b+d];
    for(let den=1;den<=b+d;den++){
      const num=Math.floor(a*den/b)+1;
      if(num*d<c*den&&Math.max(Math.abs(num),den)<Math.max(Math.abs(choice[0]),choice[1]))
        choice=[num,den];
    }
    directions.push(choice);
  }
  const last=xs[xs.length-1];
  directions.push([Math.ceil(last[0]/last[1])+1,1]);
  return directions;
}
function project(A,B,C,D) {
  const pts=seed.map(([x,y])=>[A*x+B*y,C*x+D*y]).sort((a,b)=>a[0]-b[0]);
  assert(pts.every((v,i)=>!i||pts[i-1][0]<v[0]),"projection ties");
  return pts;
}
function verifyViews() {
  assert(comb(15,3).every(([i,j,k])=>area(seed[i],seed[j],seed[k])!==0),"collinearity");
  const spectrum={3:0,4:0,5:0,6:0};
  for(const row of six) spectrum[hullSize(row.map(i=>seed[i]))]++;
  assert(spectrum[6]===0,"convex hexagon");
  const special=[7,15,23,31,39,47];
  for(const [i,j] of comb(6,2)){
    const u=special[i],v=special[j];
    const A=demands(1+(u>>4),u%16), B=demands(1+(v>>4),v%16);
    assert(A.some(([a,t])=>B.some(([b,s])=>a===b&&t!==s)),"incompatible lower-bound cases");
  }
  const masks=new Map();
  for(const [a,b] of candidateDirections())for(const dir of [-1,1])for(const orient of [-1,1]){
    const A=a*dir,B=b*dir,C=-orient*B,D=orient*A;
    const pts=project(A,B,C,D), turns=analyze(pts);
    if(!turns)continue;
    const cov=coverage(turns);
    if(!cov.mask)continue;
    const cost=Math.max(Math.abs(A),Math.abs(B));
    const prev=masks.get(cov.mask);
    if(!prev||prev.cost>cost)masks.set(cov.mask,{matrix:[A,B,C,D],labels:cov.labels,mask:cov.mask,cost});
  }
  const groups=special.map(s=>[...masks.values()].filter(r=>r.labels.includes(s))
    .sort((a,b)=>a.cost-b.cost));
  const full=(1n<<48n)-1n;
  let best=null,bestCost=Infinity;
  function select(i,got,rows,cost){
    if(cost>=bestCost)return;
    if(i===groups.length){
      if(got===full){best=rows;bestCost=cost;}return;
    }
    for(const v of groups[i])select(i+1,got|v.mask,rows.concat(v),Math.max(cost,v.cost));
  }
  select(0,0n,[],0);
  assert(best&&best.length===6,"six-view cover");
  return {seed,seed_hull_sizes:spectrum,maximum_matrix_coefficient:bestCost,
    lower_bound_cases:special.map(i=>[1+(i>>4),i%16]),views:best.map(v=>({matrix:v.matrix,
      cases:v.labels.map(i=>[1+(i>>4),i%16])}))};
}

function checkOutcomes(points) {
  const endpoints=(size,positive)=>{
    const set=new Set();
    for(const row of comb(15,size)){
      let yes=true;
      for(let i=0;i+2<size;i++){
        if((area(points[row[i]],points[row[i+1]],points[row[i+2]])>0)!==positive){yes=false;break;}
      }
      if(yes)set.add(15*row[0]+row[size-1]);
    }
    return set;
  };
  assert(endpoints(5,true).size===0,"positive five-chain");
  assert(endpoints(6,false).size===0,"negative six-chain");
  assert(endpoints(5,false).size>0,"five-point cap");
  for(const [p,n] of [[4,4],[3,5]]){
    const down=endpoints(n,false);
    assert([...endpoints(p,true)].every(pair=>!down.has(pair)),"joined opposite chains");
  }
}
function bounded(limit) {
  const cache=new Map(),cover=new Map();
  for(let a=-limit;a<=limit;a++)for(let b=-limit;b<=limit;b++){
    if(gcd(Math.abs(a),Math.abs(b))!==1)continue;
    const coords=seed.map(([x,y],i)=>[a*x+b*y,i]).sort((p,q)=>p[0]-q[0]);
    if(coords.some((p,i)=>i&&p[0]===coords[i-1][0]))continue;
    const order=coords.map(z=>z[1]).join(',');
    for(const o of [-1,1]){
      const key=order+':'+o;
      if(!cache.has(key)){
        const t=analyze(project(a,b,-o*b,o*a));
        cache.set(key,t?coverage(t):null);
      }
      const C=cache.get(key);
      if(!C||!C.mask)continue;
      const cost=Math.max(Math.abs(a),Math.abs(b)),old=cover.get(C.mask);
      if(!old||old.cost>cost)cover.set(C.mask,{M:[a,b,-o*b,o*a],cost,labels:C.labels,mask:C.mask});
    }
  }
  const picks=[7,15,23,31,39,47].map(s=>[...cover.values()].filter(v=>v.labels.includes(s)));
  let best=Infinity,chosen=[];
  function recurse(i,mask,rows,cost){
    if(cost>=best)return;
    if(i===6){if(mask===(1n<<48n)-1n){best=cost;chosen=rows.map(v=>v.M);}return;}
    for(const v of picks[i])recurse(i+1,mask|v.mask,rows.concat(v),Math.max(cost,v.cost));
  }
  recurse(0,0n,[],0);
  return {bound:limit,best:Number.isFinite(best)?best:null,matrices:chosen,
    coverage_masks:cover.size,projection_orders_and_reflections:cache.size};
}
function denominatorCertificate() {
  const critical=new Map();
  for(const [i,j] of pairs){
    const p=seed[i][1]-seed[j][1],q=seed[j][0]-seed[i][0];
    const g=gcd(Math.abs(p),q);
    critical.set(p/g+"/"+q/g,[p/g,q/g]);
  }
  const ends=[...critical.values()].sort(([a,b],[c,d])=>a*d-c*b);
  const intervals=[];
  function test(a,b,dir,orient){
    a*=dir; b*=dir;
    const t=analyze(project(a,b,-orient*b,orient*a));
    return t&&coverage(t).labels.includes(16);
  }
  for(const dir of [-1,1]) for(const orient of [-1,1]){
    assert(!test(1,0,dir,orient),"unexpected horizontal projection");
    for(let i=0;i<=ends.length;i++){
      const lo=ends[i-1],hi=ends[i];
      const probe=!lo?[Math.floor(hi[0]/hi[1])-1,1]:!hi?[Math.ceil(lo[0]/lo[1])+1,1]:[lo[0]+hi[0],lo[1]+hi[1]];
      if(test(probe[0],probe[1],dir,orient)){
        assert(lo&&hi&&hi[0]*lo[1]-lo[0]*hi[1]===1,"expected adjacent fractions");
        intervals.push({lower:lo,upper:hi,direction:dir,orientation:orient,least_denominator:lo[1]+hi[1]});
      }
    }
  }
  assert(intervals.length===2&&Math.min(...intervals.map(i=>i.least_denominator))===39,"two intervals");
  return intervals;
}
function audit() {
  const result=verifyViews();
  const bounds=[bounded(38),bounded(39)];
  assert(bounds[0].best===null&&bounds[1].best===39,"coefficient bound for this seed");
  const frozen=[[0,-1,1,0],[-3,-11,11,-3],[10,-263,263,10],[-2,-1,1,-2],[-2,-11,11,-2],[2,11,11,-2]];
  for(const family of [frozen,result.views.map(v=>v.matrix)]){
    let cover=0n;
    for(const m of family){const p=project(...m);checkOutcomes(p);cover|=coverage(analyze(p)).mask;}
    assert(cover===(1n<<48n)-1n,"incomplete family");
  }
  return {...result,integer_similarity_bounds:bounds,case_two_deletion_zero:denominatorCertificate()};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(),null,2));
