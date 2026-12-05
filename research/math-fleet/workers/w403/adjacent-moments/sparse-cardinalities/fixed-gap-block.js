// Exact integer interval verifier at large terminal orders.
const { binaryRoot } = require('./fixed-gap-census.js');
function isqrt(n) {
  let s = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) { const t = (s + n / s) >> 1n; if (t >= s) return s; s = t; }
}
function check(J,k,ord,R,cap,last) {
  const gap=2*k,K=1n<<BigInt(J),p=binaryRoot(J,gap)-BigInt(k),q=p+BigInt(gap);let P=1n;for(let i=p+1n;i<=q;i++)P*=i;
  const mask=(1n<<BigInt(last+2))-1n;
  const reciprocalDegree=Math.ceil(last/(p.toString(2).length-1))+2;
  const stats={J,k,ord,R,nodes:0,max_index:R,open:0,zero_residue:0};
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

  function bounds(c,n,D,e,HH){
    const degree=Math.min(c.length-1,Math.ceil(e/(p.toString(2).length-1))+2);
    let num=1n,den=1n;
    for(let i=1;i<=degree;i++){const b=(n+1n-BigInt(i))*D;num=num*b+c[i];den*=b;}
    const err=(n-1n)*n**BigInt(degree),w=n*(n-2n)*HH,low=num*err*w;
    return [low,low+den*w+den*err*(n-1n),den*err*(n-2n),den*err*(n-1n),den*w*err];
  }
  function visit(e,c1,c3,r1,r3,n1,n3){
    if(stats.open)return;
    if(stats.nodes>=cap||e+1>last){stats.open++;return;}
    stats.nodes++;stats.max_index=Math.max(e,stats.max_index);
    const width=Math.min(6,e+1,last-e),N=1<<width,mm=BigInt(N-1),D=1n<<BigInt(e),HH=D<<BigInt(width);
    const [s0,s1,sc,sd,sz]=bounds(ord?r1:r3,p,D,e,HH),[t0,t1,tc,td,tz]=bounds(ord?r3:r1,q,D,e,HH);
    const left=K*tz,right=P*sz,base1=left*s0-right*t1,base2=right*t0-left*s1;
    const a1=left*sc,b1=right*td,a2=right*tc,b2=left*sd;
    const df=(residue(c3,3)-residue(c1,1))&mask,g=e+1;
    if(df% (1n<<BigInt(g)))throw Error('prefix violated');
    const v=residue(c1,2);let inverse=1n;for(let i=1;i<width;i*=2)inverse=(inverse*(2n-v*inverse))&mm;
    const offset=Number(((df>>BigInt(g))*inverse)&mm), slope=Number((3n*residue(c3,4)*inverse)&mm);
    function word(c,r,n,bits){
      let count=n,step=0;
      for(let i=0;i<width;i++){step++;if((bits>>i)&1){c=insert(c,1n<<BigInt(g+i));r=advance(r,step,true);step=0;count++;}}
      if(step)r=advance(r,step,false);
      return [c,r,count];
    }
    let vr=0;
    for(let t=0;t<N&&!stats.open;t++){
      const s=(offset+slope*t)&(N-1);
      let sr=0;for(let i=0;i<width;i++)sr=2*sr+((s>>i)&1);
      const x=BigInt(ord?sr:vr),y=BigInt(ord?vr:sr);
      if(base1+a1*x-b1*y<=0n && base2+a2*y-b2*x<=0n){
        const [ac,ar,an]=word(c1,r1,n1,s),[bc,br,bn]=word(c3,r3,n3,t);
        if(BigInt(an)<=(ord?p:q)&&BigInt(bn)<=(ord?q-2n:p-2n))visit(e+width,ac,bc,ar,br,an,bn);
      }
      let bit=N>>1;while(bit && (vr&bit)){vr^=bit;bit>>=1;}if(bit)vr^=bit;
    }
  }
  const c=[1n,1n<<BigInt(R)];visit(R,c,c,[1n,1n],[1n,1n],1,1);return stats;
}

module.exports={check};
if(require.main===module){const v=process.argv.slice(2).map(Number);v[2]=!!v[2];console.log(JSON.stringify(check(...v)));}
