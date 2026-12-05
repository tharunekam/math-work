// Directed, fixed-precision reciprocal moment intervals on shallow work units.
const {binaryRoot}=require('./fixed-gap-census.js');
const fs=require('node:fs');
function layer(J,k,ordinary,R,old,stop,starts) {
  const g=2*k, K=1n<<BigInt(J),p=binaryRoot(J,g)-BigInt(k),q=p+BigInt(g);
  let P=1n;for(let n=p+1n;n<=q;n++)P*=n;
  const qs=ordinary?p:q,qt=ordinary?q:p;
  const bits=p.toString(2).length, L=Math.ceil((stop+bits+36)/(bits-1))+2;
  if(p-BigInt(L)<=BigInt(stop+2))throw Error('prefix-length bound');
  const F=1n<<BigInt(stop+q.toString(2).length+36), mask=(1n<<BigInt(stop+2))-1n;
  const next=[], stats={nodes:0,frontier:0,stop};
  function state(order){
    const lo=Array(L+1).fill(F),hi=lo.slice(),den=order-BigInt(L)-1n;
    hi[L]+=((F-1n)/den)+1n;
    return {lo,hi,actual:[1n]};
  }
  function add(prev,pos,order){
    const w=1n<<BigInt(pos),lo=prev.lo.slice(),hi=prev.hi.slice(),actual=[1n];
    for(let i=0;i<L;i++){const n=order-BigInt(i),e=BigInt(pos);
      lo[i]+=(prev.lo[i+1]>>e)/n;
      hi[i]+=((prev.hi[i+1]-1n)>>e)/n+1n;
    }
    for(let i=1;i<=prev.actual.length&&i*(i+1)/2<=stop+1;i++){
      actual.push(((prev.actual[i]||0n)+w*prev.actual[i-1])&mask);
    }
    return {lo,hi,actual};
  }
  function make(m,order){
    let st=state(order);
    while(m){const w=m&-m;st=add(st,w.toString(2).length-1,order);m^=w;}
    return st;
  }
  function actual(st,d){const c=st.actual;let n=c.at(-1);
    for(let i=c.length-2;i>=0;i--)n=(c[i]+BigInt(d+i)*n)&mask;return n;}
  const ca=K*F*q*(q-2n),cb=P*F*p*(q-1n);
  const cc=P*F*p*(p-2n),cd=K*F*q*(p-1n);
  function visit(e,S,T,sm,tm){
    stats.nodes++;const h=Math.min(6,e+1,stop-e),N=1<<h,mm=BigInt(N-1);
    const D=1n<<BigInt(e+h),U=ordinary?S:T,V=ordinary?T:S;
    const lower=(K*U.lo[0]-P*V.hi[0])*D*p*q*(q-2n)-cb;
    const upper=(P*V.lo[0]-K*U.hi[0])*D*q*p*(p-2n)-cd;
    if(!h){
      if(lower<=0n && upper<=0n)next.push([sm.toString(16),tm.toString(16)]);
      return;
    }
    const pos=e+1,diff=(actual(T,3)-actual(S,1))&mask;
    if(diff% (1n<<BigInt(pos)))throw Error('incompatible prefix');
    const a=actual(S,2);let inv=1n;
    for(let i=1;i<h;i*=2)inv=(inv*(2n-inv*a))&mm;
    const intercept=Number(((diff>>BigInt(pos))*inv)&mm);
    const slope=Number((3n*actual(T,4)*inv)&mm);
    function grow(A,v,n){
      for(let i=0;i<h;i++)if((v>>i)&1)A=add(A,pos+i,n);
      return A;
    }
    let rev=0;
    for(let t=0;t<N;t++){
      const s=(intercept+slope*t)&(N-1);
      let sr=0;for(let i=0;i<h;i++)sr=sr*2+((s>>i)&1);
      const x=BigInt(ordinary?sr:rev),y=BigInt(ordinary?rev:sr);
      if(lower+ca*x-cb*y<=0n && upper+cc*y-cd*x<=0n)
        visit(e+h,grow(S,s,qs),grow(T,t,qt),sm|(BigInt(s)<<BigInt(pos)),tm|(BigInt(t)<<BigInt(pos)));
      let bit=N>>1;while(bit&&(rev&bit)){rev^=bit;bit>>=1;}if(bit)rev^=bit;
    }
  }
  for(const [s,t] of starts){const sm=BigInt('0x'+s),tm=BigInt('0x'+t);
    visit(old,make(sm,qs),make(tm,qt),sm,tm);}
  stats.frontier=next.length;return {next,stats};
}
function run(J,k,o,R,maximum,step=72){
  const tag=[J,k,Number(o),R].join('-'),filename=__dirname+'/layer-state-'+tag+'.json';
  const base=(1n<<BigInt(R)).toString(16);
  let st={J,k,o,R,e:R,frontier:[[base,base]],layers:[]};
  if(fs.existsSync(filename))st=JSON.parse(fs.readFileSync(filename));
  while(st.frontier.length&&st.e<maximum){
    const stop=Math.min(maximum,st.e+step),r=layer(J,k,o,R,st.e,stop,st.frontier);
    st.layers.push(r.stats);st.frontier=r.next;st.e=stop;
    fs.writeFileSync(filename+'.tmp',JSON.stringify(st));fs.renameSync(filename+'.tmp',filename);
  }
  return {J,k,o,R,e:st.e,open:st.frontier.length,nodes:st.layers.reduce((n,x)=>n+x.nodes,0),layers:st.layers};
}
module.exports={layer,run};
if(require.main===module){const [J,k,o,R,m,n]=process.argv.slice(2).map(Number);
  console.log(JSON.stringify(run(J,k,!!o,R,m,n||72)));}
