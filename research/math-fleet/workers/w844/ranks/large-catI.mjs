// Recompute every rough-number and weighted prime-pair prefix in the original geometry.
// Adaptation of @tushargupta-hy upstream PRs #167887 and #168753.
export function largeCatI(source,lane){
  const name='H2EI'+(lane-2), cname='H2CatI'+(lane-2);
  const ei=source.split('namespace '+name+'\n')[1].split('end '+name)[0];
  const m=ei.match(/abbrev C := QI (\d+) (\d+) (\d+) (\d+) \(2\^10\) (\d+)/),[x,y,re,ke,mod]=m.slice(1).map(Number);
  const qend=ei.match(/theorem qfin : C (\d+) \((\d+),(\d+)\)/);
  const rows=[...ei.matchAll(/(?:abbrev|theorem) (\w+) : QI \d+ \d+ \d+ \d+ \(2\^(\d+)\) (\d+) (\d+) \((\d+),(\d+)\)/g)].map(v=>({label:v[1],d:+v[2],j:+v[4],old:[+v[5],+v[6]]}));
  rows.push({label:'qfin',d:10,j:+qend[1],old:[+qend[2],+qend[3]]});
  const limit=1024*(+qend[1]),h=2**Math.min(...rows.map(r=>r.d));
  const alive=new Uint8Array(limit).fill(1),rank=new Uint32Array(limit+1);
  function primes(n){const a=new Uint8Array(n+1).fill(1),ps=[];for(let p=2;p<=n;p++)if(a[p]){ps.push(p);for(let k=p*p;k<=n;k+=p)a[k]=0}return ps}
  const ps=primes(y),small=ps.filter(p=>p<ke),large=ps.filter(p=>p>=re);
  for(const p of small)if(p!==2)for(let i=p>>1;i<limit;i+=p)alive[i]=0;
  for(let i=0;i<limit;i++)rank[i+1]=rank[i]+alive[i];
  const b=new Float64Array(limit/h+1);
  for(let i=0;i<large.length;i++)for(let j=i+1;j<large.length;j++){
    const t=Math.floor((Math.floor(x/(large[i]*large[j]))+1)/2);
    b[Math.ceil(t/h)]+=rank[t];}
  for(let i=1;i<b.length;i++)b[i]+=b[i-1];
  const states={q0:[0,0]};for(const r of rows){const a=r.j*2**r.d;const v=[rank[a],b[a/h]];if(v[0]%mod!==r.old[0]||v[1]%mod!==r.old[1])throw Error('state mismatch '+r.label);states[r.label]=v;}
  const U=b.at(-1);let Q=0;for(let k=0;k<large.length;k++)Q+=k*(k+small.length+1-ps.length);const cat=-U-Q;
  let lean=ei
  .replace(new RegExp(`(QI ${x} ${y} ${re} ${ke} (?:\\(2\\^\\d+\\)|\\(2\\^d\\)|D'?)) ${mod}\\b`,'g'),'$1 0')
  .replace(new RegExp(`(runI ${x} ${y} d g) ${mod} 15 `,'g'),'$1 0 15 ');
  lean=lean.split('\n').map(line=>{const n=line.match(/^(?:abbrev|theorem) ((?:c|q)(?:\d+_\d+|fin)) : /);if(!n)return line;const label=n[1],v=states[label];if(!v)throw Error(label);const lhs=line.indexOf(' := ');
    let left=line.slice(0,lhs).replace(/\(\d+,\d+\)$/,'('+v.join(',')+')'),right=line.slice(lhs);
    const adv=right.match(/:= adv \d+ \d+ \d+ \d+ \(\d+,\d+\) \(\d+,\d+\)/);
    if(adv){const pred=right.match(/\] (\w+)$/)[1];right=right.replace(/(\badv \d+ \d+ \d+ \d+ )\(\d+,\d+\) \(\d+,\d+\)/,'$1('+states[pred].join(',')+') ('+v.join(',')+')')}
    return left+right;}).join('\n');
  const catSection=source.split('namespace '+cname+'\n')[1].split('end '+cname)[0];
  const decl=catSection.match(/theorem catI_res : \(∑.*\) % \d+ = \d+ := by/)[0];
  if(((cat%mod)+mod)%mod!==+decl.match(/% \d+ = (\d+)/)[1])throw Error('sum');
  const catSource=catSection.replace(decl,decl.replace('catI_res','catI_exact').replace(/ % \d+ = \d+ := by/,' = ('+cat+' : ℤ) := by')).replace(new RegExp(`\\(Int.natCast_modEq_iff \\(n := ${mod}\\)\\)`),'(Int.natCast_modEq_iff (n := 0))');
  const wrap=(n,b)=>{const o=source.lastIndexOf('namespace '+n+'\n');const st=source.lastIndexOf('\nsection\n',o);return source.slice(st+1,o)+'namespace '+n+'\n'+b+'end '+n+'\nend\n';};
  return {x,y,re,ke,smallPrimes:small.length,largePrimes:large.length,states,U,Q,cat,ei:wrap(name,lean),cc:wrap(cname,catSource)};
}
