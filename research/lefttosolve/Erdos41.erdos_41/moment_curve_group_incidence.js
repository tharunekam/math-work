'use strict';
/* Run with node moment_curve_group_incidence.js. All arithmetic is exact for the small primes below. */
function inspect(p, inputU, inputV) {
  const m = x => ((x % p) + p) % p;
  const u = m(inputU), v = m(inputV);
  const values = Array.from({length:p}, (_,i) => i);
  const inv = Array(p).fill(0);
  const root = Array(p).fill(-1);
  for (const i of values) {
    root[m(i*i)]=i;
    if (i) inv[i] = values.find(j => m(i*j) === 1);
  }
  const divide = (a,b) => { if (!m(b)) throw Error('division by zero'); return m(m(a)*inv[m(b)]); };
  const delta = m(v*v+4*u*u*u);
  if (u && delta === 0) throw Error('torus chart required');
  const group = u ? [...values.filter(a=>m(u*a*a+v*a-u*u)!==0),p] : values.slice(1);
  const identity = u ? p : 1;
  const target = u ? 0 : m(-v);
  const op = (a,b) => {
    if (!u) return m(a*b);
    if (a===p) return b;
    if (b===p) return a;
    const den=m(a+b+divide(v,u));
    return den ? divide(a*b+u,den) : p;
  };
  const type = !u || root[delta]>=0 ? 'split' : 'nonsplit';
  if(group.length!==p+(type==='split'?-1:1)) throw Error('group cardinality');
  const invert = new Map(group.map(a=>[a,group.find(b=>op(a,b)===identity)]));
  const powers = [...new Set(group.map(a=>op(op(a,a),op(a,a))))];
  if(group.length%4) return null;
  const classes=[];
  for(const a of group) {
    if(!classes.some(S=>S.has(a)))classes.push(new Set(powers.map(b=>op(a,b))));
  }
  if(classes.length!==4)throw Error('cosets');
  let groupPairs=0,mateTests=0;
  for(const a of group)for(const b of group) {
    const c=op(target,invert.get(op(a,b)));
    if(a===p || b===p || c===p) continue;
    if(m(a*b*c+u*(a+b+c)+v)!==0)throw Error('group law');
    groupPairs++;
  }
  const mate=(a,b)=>{
    const D=m(a*a-a*b-u);
    if(!D)return null;
    return m(a+divide(u*b+v,D));
  };
  const mixed=(a,b)=>{
    const D=m(a*a-a*b-u),E=m(-v-u*b-a*D),M=m(b-a);
    return m(m(M*D+E)**2-4*D**3);
  };
  const transitions=classes.map(()=>0);
  for(const a of values)for(const b of values) {
    const c=mate(a,b);
    if(c===null || m(u*a*a+v*a-u*u)===0)continue;
    if(mate(a,c)!==b)throw Error('mate involution');
    const D=m(a*a-a*b-u), Dc=m(a*a-a*c-u);
    if(m(mixed(a,b)*Dc*Dc-mixed(a,c)*D*D)!==0)throw Error('discriminant invariance');
    mateTests++;
    const sum=m(b+c-a), square=m(2*u+b*b+c*c-a*a);
    const discriminant=m(2*square-sum*sum);
    if(root[discriminant]<0)continue;
    const e=divide(sum+root[discriminant],2), f=divide(sum-root[discriminant],2);
    if(m(e**3+f**3+a**3-b**3-c**3+3*v)!==0)throw Error('cubic witness');
    if(new Set([a,b,c,e,f]).size!==5)continue;
    classes.forEach((S,i)=>{if(S.has(a)&&S.has(b)&&!S.has(c))transitions[i]++;});
  }
  return {p,u,v,type,size:group.length,group_pairs:groupPairs,mate_tests:mateTests,mixed_simple_coset_exits:transitions};
}
function run(){
  const instances=[];
  for(const p of [29,31,41,47,61,67,73,79,89,97,101,103,127,131,137,149,151,157,167,173,179,181,191,193]){
    for(const [u,v] of [[0,1],[1,0],[1,1],[2,3],[-1,1]]){
      if((v*v+4*u*u*u)%p===0)continue;
      const result=inspect(p,u,v);
      if(result)instances.push(result);
    }
  }
  return instances;
}
if(typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(run(),null,2));
