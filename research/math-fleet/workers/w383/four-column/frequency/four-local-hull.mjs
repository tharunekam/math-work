function hull4(){
  const graph=Array.from({length:16},(_,s)=>{
    const out=new Set();
    for(let l=0;l<2;l++)for(let r=0;r<2;r++)out.add((((s<<1)|l)^(s|((s>>1)|(r<<3))))&15);
    return [...out];
  });
  function mass(s){return 4-(s&1)-((s>>1)&1)-((s>>2)&1)-((s>>3)&1);}
  function gcd(a,b){return b?gcd(b,a%b):a;}
  const points=new Map();let cycles=0;
  for(let a=0;a<16;a++){
    function visit(path,seen){
      for(const v of graph[path.at(-1)]){
        if(v===a){
          cycles++;const n=path.length,L=path.reduce((s,x)=>s+1-(x&1),0),W=path.reduce((s,x)=>s+mass(x),0);
          const g=gcd(gcd(L,W),n),key=[L/g,W/g,n/g].join(',');
          points.set(key,[L,W,n,path.slice()]);
        }else if(v>a&&!(seen&(1<<v)))visit([...path,v],seen|(1<<v));
      }
    }visit([a],1<<a);
  }
  const pts=[...points.values()].sort((a,b)=>a[0]*b[2]-b[0]*a[2]||a[1]*b[2]-b[1]*a[2]);
  const min=pts.filter((a,i)=>!i||a[0]*pts[i-1][2]!==pts[i-1][0]*a[2]);
  const turn=(a,b,c)=>(b[0]*a[2]-a[0]*b[2])*(c[1]*a[2]-a[1]*c[2])-(b[1]*a[2]-a[1]*b[2])*(c[0]*a[2]-a[0]*c[2]);
  const hull=[];
  for(const q of min){while(hull.length>=2&&turn(hull.at(-2),hull.at(-1),q)<=0)hull.pop();hull.push(q);}
  return {cycles,distinctPoints:points.size,hull};
}
console.log(JSON.stringify(hull4(),null,2));
