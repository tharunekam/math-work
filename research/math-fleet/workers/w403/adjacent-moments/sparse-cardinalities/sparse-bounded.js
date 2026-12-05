// Exact integer interval verifier at large terminal orders.
const fs = require('node:fs');
function isqrt(n) {
  let s = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) { const t = (s + n / s) >> 1n; if (t >= s) return s; s = t; }
}
function check(j,ord,R,cap,last) {
  const K=1n<<BigInt(2*j+1), p=isqrt(K)-1n, q=p+2n, P=(p+1n)*q;
  const mask=(1n<<BigInt(last+2))-1n;
  const reciprocalDegree=Math.ceil(last/(p.toString(2).length-1))+2;
  const stats={j,ord,R,nodes:0,max_index:R,open:0,zero_residue:0};
  function insert(c,w) {
    const a=[1n]; for(let i=1;i<=c.length;i++) {
      const z=((c[i]||0n)+w*c[i-1])&mask;
      if(i*(i+1)/2>last+1)break;
      a.push(z);
    } return a;
  }
  function advance(c,shift,add){
    const a=c.map((x,k)=>x<<BigInt(k*shift));
    if(add){if(a.length<=reciprocalDegree)a.push(0n);for(let k=a.length-1;k>0;k--)a[k]+=a[k-1];}
    return a;
  }
  function residue(c,d){
    let x=c.at(-1);
    for(let i=c.length-2;i>=0;i--)x=(c[i]+BigInt(d+i)*x)&mask;
    return x;
  }
  function interval(c,n,D,e){
    const degree=Math.min(c.length-1,Math.ceil(e/(p.toString(2).length-1))+1);
    let num=1n,den=1n;
    for(let i=1;i<=degree;i++) {
      const b=(n+1n-BigInt(i))*D;num=num*b+c[i];den*=b;
    }
    const w=n*(n-2n)*D, err=(n-1n)*n**BigInt(degree);
    const lower=num*w*err;
    return [lower,lower+den*((n-1n)*err+w),den*w*err];
  }
  function visit(e,c1,c3,r1,r3,n1,n3){
    if(stats.open)return;
    if(stats.nodes>=cap||e>last){stats.open++;return;}
    stats.nodes++;stats.max_index=Math.max(e,stats.max_index);
    const D=1n<<BigInt(e),S=ord?r1:r3,T=ord?r3:r1;
    const x1=(p*D+S[1])*(p-1n),x2=(q*D+T[1])*(q-1n);
    const a=K*q*(q-1n),b=P*p*(p-1n);
    if(a*x1>b*(x2+q-1n+D)||b*x2>a*(x1+p-1n+D))return;
    const [sl,sh,sd]=interval(S,p,D,e),[tl,th,td]=interval(T,q,D,e);
    if(K*sl*td>P*th*sd||P*tl*sd>K*sh*td)return;
    const v=(residue(c1,1)-residue(c3,3))&mask;
    if(!v){stats.zero_residue++;stats.open++;return;}
    const end=(v&-v).toString(2).length-1;
    for(let i=e+1;i<=end&&!stats.open;i++){
      if(i>last){stats.open++;break;}
      const W=1n<<BigInt(i),delta=i-e;
      const has1=BigInt(n1)<(ord?p:q),has3=BigInt(n3)<(ord?p:p-2n);
      if(i<end){if(has1&&has3)visit(i,insert(c1,W),insert(c3,W),advance(r1,delta,true),advance(r3,delta,true),n1+1,n3+1);}
      else {
        if(has1)visit(i,insert(c1,W),c3,advance(r1,delta,true),advance(r3,delta,false),n1+1,n3);
        if(has3)visit(i,c1,insert(c3,W),advance(r1,delta,false),advance(r3,delta,true),n1,n3+1);
      }
    }
  }
  const c=[1n,1n<<BigInt(R)];visit(R,c,c,[1n,1n],[1n,1n],1,1);return stats;
}
const root=__dirname, input=JSON.parse(fs.readFileSync(root+'/sparse-101-1000.json'));
const output=root+'/sparse-bounded-1000.jsonl';
const done=new Set();
if(fs.existsSync(output))for(const line of fs.readFileSync(output,'utf8').trim().split('\n').filter(Boolean)){
  const r=JSON.parse(line); if(!r.open)done.add([r.j,r.ord,r.R].join('/'));
}
for(const t of input.runs){
  if(!t.unresolved||done.has([t.j,t.ord,t.R].join('/')))continue;
  const r=check(t.j,t.ord,t.R,Number(process.argv[2]||100000),Number(process.argv[3]||680));
  fs.appendFileSync(output,JSON.stringify(r)+'\n');
  console.log(t.j,r.nodes,r.max_index,r.open);
}
