function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true}
function product([x,y],[z,w],p){return [(x*z+2*y*w)%p,(x*w+y*z)%p]}
function power(x,n,p){let v=[1,0];for(;n;n>>=1,x=product(x,x,p))if(n&1)v=product(v,x,p);return v}
function screen(v,z,limit,primeLimit=1800){
  const filters=[];
  for(let p=3;p<=primeLimit;p+=2){
    if(!prime(p)||p===5)continue;
    const step=power([3,2],48,p),qres=new Set();
    for(let x=0;x<p;x++)qres.add(x*x%p);
    let pair=[v%p,z%p],start=pair.join(','),cycle=[];
    do{cycle.push(qres.has((321+20*pair[1])%p));pair=product(pair,step,p);
      if(cycle.length>2*p+2)throw Error('Period not closed');}while(pair.join(',')!==start);
    if(!cycle[0])throw Error('Base positive control');
    if(!cycle.every(Boolean))filters.push({p,cycle,num:cycle.filter(Boolean).length});
  }
  filters.sort((a,b)=>a.num/a.cycle.length-b.num/b.cycle.length);
  const left=[];
  for(let i=-limit;i<=limit;i++){
    let ok=true;
    for(const {cycle} of filters){let j=i%cycle.length;if(j<0)j+=cycle.length;if(!cycle[j]){ok=false;break}}
    if(ok)left.push(i);
  }
  return {seed:[v,z],index_min:-limit,index_max:limit,prime_limit:primeLimit,
    independent_moduli:filters.length,surviving_indices:left};
}

function verify(){
  const seeds=[];
  for(let b=-25;b<=25;b++){
    const a=Math.floor(Math.sqrt(161+2*b*b));
    if(a*a===161+2*b*b)seeds.push([a,b]);
  }
  const orbits=[];
  for(const [a,b] of seeds){
    const first=[a,(b+1440)%1440];let point=first,period=0;const residues=[];
    do{
      if(point[1]===32)residues.push(period);
      point=product(point,[17,12],1440);period++;
      if(period>24)throw Error('Unexpected congruence period');
    }while(point[0]!==first[0]||point[1]!==first[1]);
    orbits.push({seed:[a,b],period,residues});
  }
  if(!prime(135241))throw Error('Incorrect resultant factorization');
  return {orbits,screen:[[47,32],[16337,11552]].map(([a,b])=>screen(a,b,1000000))};
}
module.exports={verify};
if(require.main===module){
  const r=verify();require('node:assert/strict').deepEqual(r,require('./b18-intersection-screen.json'));
  console.log('Verified all eight residue orbits and both million-index bounds.');
}
