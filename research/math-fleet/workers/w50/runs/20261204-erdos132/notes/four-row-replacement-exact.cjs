function certify () {
  const modulus=[1,-2,-3,1];
  function reduce(p){p=p.slice();while(p.length>3){const k=p.length-4, a=p.at(-1);for(let j=0;j<4;j++)p[k+j]-=a*modulus[j];p.pop()}while(p.length<3)p.push(0);return p}
  function add(p,q){return reduce([0,1,2].map(i=>(p[i]||0)+(q[i]||0)))}
  function mul(p,q){const c=Array(p.length+q.length-1).fill(0);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)c[i+j]+=p[i]*q[j];return reduce(c)}
  const t=[0,1,0], inv=[2,3,-1]; // t(2+3t-t²)=1
  const one=[1,0,0], key=p=>reduce(p).join(',');
  if(key(mul(t,inv))!==key(one))throw Error('reciprocal');
  const polynomials=[];
  for(const sx of [-1,1])for(const sy of [-1,1]){
    const dx=[1-sx,-1,0], y2=add(add(inv,t),[-2*sy]);
    polynomials.push(key(add(mul(dx,dx),y2)))
  }
  const required=[[4],[0,4],[4,4],[8]].map(key).sort();
  if(String(polynomials.sort())!==String(required))throw Error('cubic distance row');
  const f=t=>((t-3)*t-2)*t+1, intervals=[[-1,0],[0,1],[3,4]];
  if(intervals.some(([l,r])=>f(l)*f(r)>=0))throw Error('root intervals');
  const rational=[];
  for(const x of [-2,2])for(const y of [-1,1])rational.push((2-x)**2+(-3-y)**2);
  rational.sort((a,b)=>a-b);
  if(String(rational)!=='4,16,20,32')throw Error('rational row');
  return {modulus,representative:'a=1, b²=t, x=1−t, y=1/√t',cubicRowInPowerBasis:required,rationalRow:rational,isolatingIntervals:intervals}
}

console.log(JSON.stringify(certify(), null, 2));
