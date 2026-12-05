export function polygonRelations() {
  const values=new Map();
  function trim(a) {const v=a.slice();while(v.length&&v.at(-1)===0n)v.pop();return v;}
  function mul(a,b) {
    const v=Array(a.length+b.length-1).fill(0n);
    a.forEach((x,i)=>b.forEach((y,j)=>{v[i+j]+=x*y;}));
    return trim(v);
  }
  function quotient(a,b) {
    const x=a.slice(),q=Array(Math.max(0,a.length-b.length+1)).fill(0n);
    for(let i=q.length-1;i>=0;i--){q[i]=x[i+b.length-1];for(let j=0;j<b.length;j++)x[i+j]-=q[i]*b[j];}
    if(trim(x).length)throw Error('invalid exact division');
    return trim(q);
  }
  function unit(k) {const a=Array(k+1).fill(0n);a[0]=-1n;a[k]=1n;return a;}
  function phi(k) {
    if(values.has(k))return values.get(k);
    let x=unit(k);for(let j=1;j<k;j++)if(k%j===0)x=quotient(x,phi(j));
    values.set(k,x);return x;
  }
  const prime=p=>p>1&&!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(i=>p%i===0);
  const rows=[];
  for(let n=3;n<=25;n++){
    const N=2*n;
    let p=N*Math.ceil(3000/N)+1;
    while(!prime(p))p+=N;
    let w=1;
    while(++w<p){let y=1,i=0;do{y=y*w%p;i++;}while(y!==1&&i<=N);if(i===N)break;}
    if(w===p)throw Error('missing primitive residue');
    const proper=[];
    for(let j=2;j<=N;j++)if(N%j===0&&prime(j))proper.push(N/j);
    let f=phi(N);for(const k of proper)f=mul(f,unit(k));
    rows.push({n,N,p,w,relation:phi(N).map(Number),proper,quotient:quotient(f,unit(N)).map(Number)});
  }
  return rows;
}
