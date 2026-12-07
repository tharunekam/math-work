// Direct signed-total divisor enumeration is independent of the new height windows.
import { execFileSync } from 'node:child_process';
const small=[{"n":3,"L":16,"B":17,"H":27},{"n":3,"L":17,"B":17,"H":29},{"n":3,"L":160,"B":176,"H":300},{"n":3,"L":681,"B":689,"H":1100},{"n":4,"L":370,"B":390,"H":640},{"n":4,"L":3119,"B":3119,"H":5348},{"n":45,"L":320,"B":330,"H":600},{"n":8,"L":15,"B":15,"H":28},{"n":3,"L":17,"B":17,"H":99999}];
const large=[
  {n:13527,L:8480140803,B:8480140803,H:14475142192,lo:1318702068,hi:1318702068,expected:['-5918869029,-5558772470,7237571096']},
  {n:7872,L:6301161791,B:6301161791,H:18701473392,lo:137541878,hi:137541878,expected:['-9350736697,3288122773,9213194818']}
];
function integerRoot(n) {
  if(n<2n)return n;
  let t=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const u=(t+n/t)/2n;if(u>=t)return t;t=u;}
}
function oracle({n,L,B,H}) {
  const found=new Set();
  for(let t=L;t<=B;t++)if(t%2===1)for(const sign of [-1n,1n]){
    const T=sign*BigInt(t),num=T**3n-T-24n*BigInt(n);
    if(num%24n!==0n)continue;
    const C=num/24n,m=C<0n?-C:C;
    if(m===0n)throw Error('zero product outside tested domain');
    for(let a=1n;a**3n<=m;a++)if(C%a===0n)for(const u of [-a,a]){
      const b=T-u,d=b*b-4n*(C/u);if(d<0n)continue;
      const r=integerRoot(d);if(r*r!==d||(b+r)%2n!==0n)continue;
      const v=(b+r)/2n, w=b-v,xyz=[u,v,w].map(k=>T-2n*k);
      if(xyz.every(x=>(x<0n?-x:x)<=BigInt(H)))continue;
      if(xyz.reduce((s,x)=>s+x**3n-x,0n)!==24n*BigInt(n))throw Error('oracle');
      found.add(xyz.map(x=>(x-1n)/2n).sort((a,b)=>a<b?-1:a>b?1:0).join(','));
    }
  }
  return [...found].sort();
}
const rows=[...small.map(r=>({...r,expected:oracle(r)})),...large];
for(const r of rows) {
  const args=['--total',r.n,r.L,r.B,r.H,...(r.lo===undefined?[]:[r.lo,r.hi])].map(String);
  if(process.argv[2]){
    const log=execFileSync(process.argv[2],args,{encoding:'utf8'});
    const actual=log.split('\n').flatMap(s=>s.startsWith('witness ')?[s.split(' ').slice(1,4).join(',')]:[]).sort();
    if(JSON.stringify(actual)!==JSON.stringify(r.expected))throw Error(JSON.stringify({args,actual,expected:r.expected}));
    if(!log.includes('witnesses='+actual.length+'\n'))throw Error('summary mismatch');
  }
  console.log(JSON.stringify({args,expected:r.expected}));
}
