function evenAudit(rows) {
  const out=[];
  for(const [n,...r] of rows) {
    if(n%2)continue;
    const a=r.map(BigInt),u=[];
    for(let i=0;i<a.length;i++)u.push(a[i]-(u[i-1]||0n));
    if(u.pop()!==0n||u.some(x=>x<0n))throw Error('invalid edge factor');
    const get=i=>u[i]||0n,E=[1n,2n,4n,1n];
    const c=Array.from({length:u.length+2},(_,i)=>{const d=i-1;return get(d)+get(d-1)-get(d+1)+(E[i]||0n);});
    const mom=(a,m,j)=>a.reduce((s,x,i)=>s+x*BigInt(i+j)**BigInt(m),0n);
    const M=mom(u,0,0),S=mom(u,1,0),V=mom(u,2,0),N=2n*M;
    if(c.some(x=>x<0n)||mom(c,0,-1)!==M+8n||mom(c,1,-1)!==S+2n*M+5n||mom(c,2,-1)!==V+4n*S+9n)throw Error('edge moments at '+n);
    if(mom(a,2,0)*N-mom(a,1,0)**2n!==4n*(M*V-S*S)+M*M)throw Error('variance coupling '+n);
    out.push([n,String(M),String(u.reduce((a,b)=>a>b?a:b)),String(M*V-S*S),String(M*M)]);
  }
  return out;
}
const fs=require('node:fs'),path=require('node:path');
const infile=process.argv[2]||path.join(__dirname,'../../enumeration/signed-sphere-polynomials-2-1024.csv');
const input=fs.readFileSync(infile,'utf8').trim().split(/\r?\n/).slice(1).map(r=>r.split(',').map(Number));
const data=evenAudit(input);
const csv='n,edge_mass,edge_peak,edge_variance_num,edge_variance_den\n'+data.map(r=>r.join(',')).join('\n')+'\n';
if(csv!==fs.readFileSync(path.join(__dirname,'even-edge-moments.csv'),'utf8'))throw Error('row mismatch');
console.log('verified',data.length,'signed even-level edge factors and exact variance transfer');
