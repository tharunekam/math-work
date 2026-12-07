function crossDiamond(){
  const pins=[[0,0],[1,0],[0,1],[1,-1]],forms=[];
  for(const [x,y] of pins)for(let j=0;j<4;j++){
    const H=2*x+y,J=x+2*y;
    forms.push([-x,-y, j===1?-H:j===2?-J:j===3?J-H:0, j===1?-J:j===2?H-J:j===3?-H:0, +(j===1||j===3),+(j===2)-(j===3),x*x+x*y+y*y+(j!==0)]);
  }
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function product(x,y){const z=x*y;if(!Number.isSafeInteger(z))throw Error("inexact product");return z}
  function prim(v){if(v.some(x=>!Number.isSafeInteger(x)))throw Error('unsafe');const g=v.reduce(gcd,0);return g?v.map(x=>x/g):v}
  function insert(basis,row){let v=row;for(let j=0;j<6;j++){if(!v[j])continue;if(basis[j]){const a=basis[j][j],b=v[j];v=prim(v.map((x,k)=>product(a,x)-product(b,basis[j][k])));continue}
      const B=[...basis];B[j]=v;return B}
    return v[6]?null:basis;
  }
  function canonical(B){const rows=B.map(q=>q&&[...q]);for(let j=5;j>=0;j--)if(rows[j])for(let i=0;i<j;i++)if(rows[i]&&rows[i][j]){
    const a=rows[j][j],b=rows[i][j];rows[i]=prim(rows[i].map((x,k)=>product(a,x)-product(b,rows[j][k])))}
    return rows.map((q,i)=>q&&q.map(x=>x*Math.sign(q[i])));
  }
  const groups=new Map(),stats={equation_consistent_partition_leaves:0,rational_linear_flats:0};let max=0;
  function enumerate(i,refs,B){if(i===16){stats.equation_consistent_partition_leaves++;const r=canonical(B),key=JSON.stringify(r);if(!groups.has(key))groups.set(key,r);return}
    for(const j of refs){const next=insert(B,forms[i].map((x,k)=>x-forms[j][k]));if(next)enumerate(i+1,refs,next)}
    if(refs.length<4)enumerate(i+1,[...refs,i],B);
  }
  enumerate(0,[],Array(6).fill(null));stats.rational_linear_flats=groups.size;
  const byRank={},families=[],actual=[];
  for(const B of groups.values()){const rank=B.filter(Boolean).length;byRank[rank]=(byRank[rank]||0)+1;if(rank<6){families.push(B);continue}
    const den=B.reduce((acc,r,i)=>acc/gcd(acc,r[i])*r[i],1),[a,b,u,v,c,d]=B.map((r,i)=>-r[6]*(den/r[i]));const valid=u*u+u*v+v*v===den*den&&a*u+b*v===c*den&&-a*v+b*(u+v)===d*den;
    if(valid){const tx=2*a-b,ty=2*b-a;const Y=[[tx,ty],[tx+3*u,ty+3*v],[tx-3*v,ty+3*(u+v)]],D=3*den;
      Y.push([tx+3*(u+v),ty-3*u]);const shared=Y.filter(([x,y])=>pins.some(([s,t])=>x===D*s&&y===D*t)).length;
      actual.push({numerators:Y,den:D,shared});
    }}
  return {stats,byRank,families,actual};
}
function checkLines(families){
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const trim=v=>{while(v.length&&v[v.length-1]===0)v.pop();if(!v.length)return [];const g=v.reduce(gcd,0)*Math.sign(v[v.length-1]);return v.map(x=>x/g)};
  const rem=(v,w)=>{let r=trim([...v]);while(r.length>=w.length){const n=r.length-w.length,a=r[r.length-1],b=w[w.length-1];r=trim(r.map((x,i)=>b*x-(i>=n?a*w[i-n]:0)))}return r};
  const pg=(v,w)=>{let x=trim([...v]),y=trim([...w]);while(y.length){let r=rem(x,y);x=y;y=r}return x};
  return families.map(B=>{const f=B.indexOf(null),D=B.reduce((a,v,i)=>v?a/gcd(a,v[i])*v[i]:a,1);
    const z=B.map((r,i)=>r?[-D*r[6]/r[i],-D*r[f]/r[i]]:[0,D]);
    const F=t=>{const [a,b,u,v,c,d]=z.map(([j,k])=>j+k*t);return [u*u+u*v+v*v-D*D,a*u+b*v-c*D,-a*v+b*(u+v)-d*D]};
    const v=F(0),w=F(1),y=F(-1),P=v.map((c,i)=>[2*c,w[i]-y[i],w[i]+y[i]-2*c]);
    return {free_index:f,common:pg(pg(P[0],P[1]),P[2])}
  })
}
function exactDiamondNetwork(rational){
  const pins=[[0,0],[6,0],[0,6],[6,-6]].map(([x,y])=>[x,0,y,0]);
  const sq=(a,b)=>[a*a+3*b*b,2*a*b];
  function dist(u,v){const x=u[0]-v[0],X=u[1]-v[1],y=u[2]-v[2],Y=u[3]-v[3],xx=sq(x,X),yy=sq(y,Y);return [xx[0]+yy[0]+x*y+3*X*Y,xx[1]+yy[1]+x*Y+y*X]}
  function sign([a,b]){if(a===0)return Math.sign(b);if(b===0||Math.sign(a)===Math.sign(b))return Math.sign(a);return Math.sign(a)*Math.sign(a*a-3*b*b)}
  const shared=(x,y)=>x.every((v,i)=>v===y[i]);
  function label(A,B){const Q=A.flatMap(p=>B.map(q=>dist(p,q)));if(Q.some(([x,y])=>sign([x-108,y])>0||(!y&&[0,36,108].includes(x))))return null;return [...new Set(Q.map(x=>x.join(',')))].sort().join(';')}
  const choices=new Map();for(const {numerators,den,shared} of rational){if(shared)continue;const S=numerators.map(([x,y])=>[x*(6/den),0,y*(6/den),0]);if(label(pins,S))choices.set(JSON.stringify([...S].sort()),S)}
  const perpendicular=pins.map(([x,_,y])=>[3,(-(x-3)-2*y)/3,0,(2*(x-3)+y)/3]);choices.set('rot90',perpendicular);
  const catalog=[pins,...choices.values()];const palettes=catalog.map(A=>catalog.map(B=>label(A,B)));
  const cliques=[];for(let m=1;m<2**catalog.length;m+=2){const ids=catalog.map((_,i)=>i).filter(i=>(m>>i)&1);let ok=true;for(const i of ids)for(const j of ids)if(i<j&&(!palettes[i][j]||palettes[i][j].split(';').length>4))ok=false;if(ok)cliques.push(ids)}
  return {catalog,palettes,cliques};}
function diamondReport(){
  const r=crossDiamond(),g=checkLines(r.families);
  if(g.filter(x=>x.common.length!==1).length!==1||!g.some(x=>x.free_index===5&&x.common.join(',')==='-1,2,2'))throw Error('unexpected pencil');
  const net=exactDiamondNetwork(r.actual);
  const cliqueTotals={};for(const s of net.cliques){cliqueTotals[s.length]=(cliqueTotals[s.length]||0)+1;if(s.length>=3){if(s.length>3)throw Error('four good diamonds');const [i,j,k]=s;if(net.palettes[i][j]!==net.palettes[i][k]||net.palettes[i][j]!==net.palettes[j][k])throw Error('mixed triangle')}}
  const P=[[0,0],[3,0],[0,3],[3,-3]],A=[3,12,21],q=(s,t)=>{const x=s[0]-t[0],y=s[1]-t[1];return x*x+x*y+y*y};
  const obs=new Map();for(const f of [1,4,7])for(const g of [1,4,7])for(const k of [1,4,7]){
    const a=1+(f-g)/3,b=1+(f-k)/3,w=[2*a-b,2*b-a];if(P.every(v=>A.includes(q(w,v))))obs.set(w.join(','),w)}
  const candidates=[...obs.values()],diamonds=new Map();
  for(const v of r.actual){const B=v.numerators.map(([x,y])=>[3*x/v.den,3*y/v.den]);if(B.every(w=>obs.has(w.join(','))))diamonds.set(JSON.stringify([...B].sort()),B)}
  const summary={};for(const B of diamonds.values()){
    const V=candidates.filter(w=>B.every(v=>A.includes(q(w,v))));
    for(let m=0;m<2**V.length;m++){const C=V.filter((_,i)=>(m>>i)&1);if(![3,4].includes(C.length)||C.some((w,i)=>C.slice(0,i).some(v=>![9,27].includes(q(w,v)))))continue;
      const S=[...P,...B,...C],occ={};for(let i=0;i<S.length;i++)for(let j=0;j<i;j++){const d=q(S[i],S[j]);occ[d]=(occ[d]||0)+1}
      const R=Object.values(occ).filter(x=>x<=S.length).length;if(R<2)throw Error('one rare survivor');const key=JSON.stringify([S.length,R,occ]);summary[key]=(summary[key]||0)+1;
    }}
  return {partitions:r.stats,ranks:r.byRank,pencils:g,observer_catalogue:net.catalog,normalized_squared_palettes:net.palettes,cliqueTotals,three_diamond_cliques:net.cliques.filter(s=>s.length===3),prime_three_fixed_palette_observers:candidates,prime_three_spectra:summary};
}
console.log(JSON.stringify(diamondReport(),null,2));
