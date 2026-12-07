function sums(A,k,reps) {
  const out=[];
  function gen(i,left,sum) {
    if(!left){out.push(sum);return;}
    for(let j=i;j<A.length;j++)gen(j,left-1,sum+A[j]);
  }
  gen(0,k,0);
  return reps ? [...new Set(out)] : out;
}
function unique(A,h) {
  const s=sums(A,h,false);return s.length===new Set(s).size;
}
function E(A,k) {
  const ret=new Set([0]);
  for(let j=1;j<=k;j++){const t=sums(A,j,true);for(const a of t)for(const b of t)ret.add(a-b);}
  return ret;
}
function condition(A,h,ds) {
  const levels=Array.from({length:h+1},(_,k)=>E(A,k));
  function test(i,mass,signed,active) {
    if(i===ds.length)return !active||!levels[h-mass].has(signed);
    for(let m=mass-h;m<=h-mass;m++)
      if(!test(i+1,mass+Math.abs(m),signed+m*ds[i],active||m!==0))return false;
    return true;
  }
  return test(0,0,0,false);
}
let seeds=0,tests=0,feasible=0,oddPass=0;
for(let h=2;h<=5;h++)for(let mask=1;mask<128;mask++) {
  const A=Array.from({length:7},(_,i)=>i).filter(i=>mask&(1<<i));
  if(!unique(A,h))continue;
  seeds++;
  for(let d=1;d<=9;d++)for(let e=0;e<=4;e++) {
    const ds=e?[d,e]:[d],expected=condition(A,h,ds);
    const sites=[...A,1000,1000+d];
    if(e)sites.push(100000,100000+e);
    const got=unique(sites,h);
    if(got!==expected)throw Error("detached test "+[h,A,d,e]);
    tests++;if(got)feasible++;
  }
}
for(let mask=1;mask<256;mask++) {
  const ds=Array.from({length:8},(_,i)=>2*i+1).filter((_,i)=>mask&(1<<i));
  if(!condition([],3,ds))throw Error("odd list");
  oddPass++;
}
console.log(JSON.stringify({seeds,tests,feasible,oddPass}));
