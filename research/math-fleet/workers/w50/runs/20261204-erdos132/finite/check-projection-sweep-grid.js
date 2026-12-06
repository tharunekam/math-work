// Check the two middle-barrier inequalities in the signed rational slope sweep.
function gcd(a,b){return b ? gcd(b,a%b) : a;}
function run() {
  let configs=0,even=0,crossings=0,wraps=0,minOne=Infinity,minTwo=Infinity;
  const P=Array.from({length:16},(_,i)=>[5*(i>>2)+i%4,i%4]);
  const dir=P.map(([a,b])=>P.map(([x,y])=>{
    if(x===a)return '';
    let v=b-y,h=a-x;if(h<0){v=-v;h=-h;}const g=gcd(Math.abs(v),h);return v/g+'/'+h/g;
  }));
  for(let mask=0;mask<65536;++mask){
    const A=P.map((_,i)=>i).filter(i=>mask&(1<<i));
    const n=A.length;if(n<4||n%2)continue;++even;
    const m=n/2;
    const slopes=[...new Set(A.flatMap(x=>A.filter(y=>x<y).map(y=>dir[x][y])))].map(s=>s.split('/').map(Number));
    slopes.sort((a,b)=>a[0]*b[1]-b[0]*a[1]);
    if(slopes.length<2)continue;
    ++configs;
    const cross=[];
    for(let i=0;i<slopes.length;++i){
      const [num,den]=slopes[i];const I=A.map(j=>P[j][1]*den-P[j][0]*num);
      const ix=I.map((_,k)=>k);
      const left=new Set([...ix].sort((a,b)=>I[a]-I[b]||P[A[a]][0]-P[A[b]][0]).slice(0,m));
      const right=new Set([...ix].sort((a,b)=>I[a]-I[b]||P[A[b]][0]-P[A[a]][0]).slice(m));
      const d=[...left].filter(k=>right.has(k)).length;
      if(d)cross.push([i,d]);
    }
    if(cross.length<2||2*cross.reduce((s,x)=>s+x[1],0)<n)throw Error('mass '+mask);
    for(let i=0;i<cross.length;++i){
      const [a,u]=cross[i],[b,v]=cross[(i+1)%cross.length],g=(b-a+slopes.length)%slopes.length;
      if(g<u)throw Error('one-gap '+mask);
      if(g<u+v)throw Error('two-gap '+mask+'@'+a+' '+u+' '+v+' '+g);
      minOne=Math.min(minOne,g-u);minTwo=Math.min(minTwo,g-u-v);++crossings;if(b<a)++wraps;
    }
  }
  return {even,configs,crossings,wraps,minOne,minTwo};
}
console.log(JSON.stringify(run()));