// Exact independent replay, using BigInt coordinates and pair determinants.
const assert=(x,m="assertion failed")=>{if(!x)throw Error(m)};
const N=([x,y])=>x*x+y*y;
const times=([x,y],[u,v])=>[x*u-y*v,x*v+y*u];
const dist=([x,y],[u,v])=>(x-u)**2n+(y-v)**2n;
const det=([x,y],[u,v])=>x*v-y*u;
const abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x}
const cmp=(a,b)=>a<b?-1:a>b?1:0;
const lex=(a,b)=>cmp(a[0],b[0])||cmp(a[1],b[1]);
const orbit=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]];
const key=z=>z.join(",");
function factor(p){for(let i=1;i<=p;i++)for(let j=1;i*i+j*j<=p;j++)if(i*i+j*j===p)return [BigInt(i),BigInt(j)];throw Error("nonsplit")}
function getBases(blocks){
  let bases=[[1n,0n]];
  for(const block of blocks){
    const newBases=[];
    for(const f of block){
      let w=[1n,0n];
      for(const p of block){let [x,y]=factor(p);w=times(w,[x,p===f?-y:y])}
      for(const z of bases)newBases.push(times(z,w));
    } bases=newBases;
  }return bases;
}
function makeMasks(blocks,T){
  const maps=[new Map(),new Map()];const r=Math.floor(Math.sqrt(T));
  for(const base of getBases(blocks))for(let x=-r;x<=r;x++)for(let y=-r;y<=r;y++){
    const v=x*x+y*y;if(!v||v>T)continue;
    const a=orbit(times(base,[BigInt(x),BigInt(y)])).sort(lex)[0];
    maps[v%2].set(key(a),a);
  }
  const count=Math.min(maps[0].size,maps[1].size);
  return maps.map(m=>[...m.values()].sort((a,b)=>cmp(N(a),N(b))||lex(a,b)).slice(0,count).flatMap(orbit));
}
function run(blocks,t){
  const ps=blocks.flat().map(BigInt),q=ps.reduce((a,b)=>a*b,1n),T=BigInt(t);
  const [A,B]=makeMasks(blocks,t),n=A.length;
  assert(n===B.length&&new Set([...A,...B].map(key)).size===2*n);
  for(const a of [...A,...B])assert(N(a)>0n&&N(a)%q===0n&&N(a)<=q*T);
  const labels=new Set();let gD=0n;
  for(const a of A)for(const b of B){
    const d=dist(a,b);labels.add(d);gD=gcd(gD,d);
    for(const block of blocks)assert(block.some(p=>d%BigInt(p)===0n),"coverage");
  }
  let collisions=0,far=0,minrow=n,maxfiber=0,nontrivial=0,full=0,maxC=1n,ratio=[0n,1n];
  for(const [X,Y] of [[A,B],[B,A]])for(const a of X){
    const U=N(a)/q,rows=new Map();
    for(const b of Y){const d=dist(a,b);if(!rows.has(d))rows.set(d,[]);rows.get(d).push(b)}
    minrow=Math.min(minrow,rows.size);
    for(const bs of rows.values()){
      maxfiber=Math.max(maxfiber,bs.length);
      for(const b of bs){
        let C=1n;for(const p of ps)if(det(a,b)%p!==0n)C*=p;
        if(C>4n*T*U*U){far++;assert(bs.length===1,"far collision")}
      }
      for(let j=0;j<bs.length;j++)for(let k=j+1;k<bs.length;k++){
        const b=bs[j],c=bs[k];collisions++;
        const dx=b[0]-c[0],dy=b[1]-c[1],g=gcd(dx,dy),d=[dx/g,dy/g];
        const M=N(d),h=a[0]*d[0]+a[1]*d[1];
        assert(2n*g*h===N(b)-N(c));
        let E=1n,F=1n,G=1n,C=1n;
        for(const p of ps){
          const all=[det(a,b),det(a,c),det(b,c)].every(z=>z%p===0n);
          if(!all)C*=p;
          if(h%p!==0n){G*=p;assert(g%p===0n)}
          else if(M%p===0n){E*=p;assert(all&&[a,b,c].every(z=>det(z,d)%p===0n))}
          else {F*=p;assert(a[0]%p===0n&&a[1]%p===0n)}
        }
        const Q=q/E,den=4n*T*U*U;
        assert(E*F*G===q&&U%F===0n&&M%E===0n&&Q%C===0n);
        assert(Q*(M/E)<=4n*T*F*F&&Q<=den);
        if(N(b)===N(c))assert(Q<=U);
        if(C>maxC)maxC=C;
        if(Q*ratio[1]>ratio[0]*den)ratio=[Q,den];
        if(Q>1n)nontrivial++;if(F>1n)full++;
      }
    }
  }
  return {blocks,T:t,q:q.toString(),n,K:labels.size,gcd:gD.toString(),mixed_pairs:n*n,collisions_both_colors:collisions,far_edges_both_colors:far,minrow,maxfiber,max_conflict:maxC.toString(),maximum_Q_over_4TU2:ratio.map(String),nontrivial_Q:nontrivial,nontrivial_F:full};
}
const cases=[...[12,28,64].map(t=>[[[5,13,17],[101,109,113]],t]),...[8,16].map(t=>[[[5,13,17],[101,109,113],[1009,1013,1021]],t])];
const results=cases.map(([b,t])=>run(b,t));
console.log(JSON.stringify(results,null,2));
