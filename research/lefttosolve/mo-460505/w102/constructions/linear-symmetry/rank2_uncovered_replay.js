function verify(){
 const N=2187,p=[1,3,9,27,81,243,729],V=Array.from({length:N},(_,i)=>p.map(x=>Math.floor(i/x)%3));
 const enc=v=>v.reduce((s,x,j)=>s+x*p[j],0),norm=V.map(v=>v.find(x=>x)===2?enc(v.map(x=>2*x%3)):enc(v));
 const plus=(a,b)=>enc(V[a].map((x,j)=>(x+V[b][j])%3)),minus=a=>plus(a,a);
 const add=(a,b)=>(a%3+b%3)%3+3*((Math.floor(a/3)+Math.floor(b/3))%3);
 const neg=a=>add(a,a),mul=(a,b)=>((9+(a%3)*(b%3)-Math.floor(a/3)*Math.floor(b/3))%3)+3*((a%3*Math.floor(b/3)+b%3*Math.floor(a/3))%3);
 const square=a=>mul(a,a),cube=a=>mul(square(a),a),trace=a=>2*(a%3)%3;
 const cases=[
 [0,0,[0,1,12,13,27,28,42,43,63,64,84,85],[1,3,10,12],[265,343,777,858,993,1258]],
 [0,1,[0,1,12,13,27,28,42,43,63,64,84,85],[1,3,10,12],[265,343,759,840,993,1258]],
 [1,1,[0,4,10,14,27,31,38,39,55,59,92,93],[1,3,9,13],[309,360,760,781,999,1240]]
 ];
 const out=[];
 for(const [b,d,labels,H,uncovered] of cases){
  function act(x,a){const u=x%9,v=Math.floor(x/9)%3,k=Math.floor(x/27)%9,t=Math.floor(x/243);return add(u,add(mul(a,k),add(neg(mul(square(a),t)),mul(mul(b,cube(a)),t))))+9*((v+trace(mul(mul(d,cube(a)),t)))%3)+27*add(k,mul(a,t))+243*t}
  const S=new Set(H);
  for(const i of labels){const t=[1,3,4,7][Math.floor(i/27)],u=Math.floor(i%27/3),v=i%3,x=u+9*v+243*t;for(let a=0;a<9;a++)S.add(norm[act(x,a)])}
  if(S.size!==112)throw Error("cap size");
  const shorts=[...S],results=[];
  for(const r of uncovered){
   if(S.has(r)||r<27||norm[r]!==r)throw Error("invalid target");
   const hosts=new Map();
   for(let i=0;i<shorts.length;i++)for(let j=0;j<i;j++){
    const x=shorts[i],y=shorts[j],pts=new Set();
    // All 27 signed vector combinations, then projectivize; dimension-three spans have 13 directions.
    for(const R of [0,r,minus(r)])for(const X of [0,x,minus(x)])for(const Y of [0,y,minus(y)]){const z=plus(plus(R,X),Y);if(z)pts.add(norm[z])}
    if(pts.size!==13||[...pts].filter(x=>S.has(x)).length!==4)continue;
    const P=[...pts].sort((a,b)=>a-b);hosts.set(P.join(","),P);
   }
   let clashes=0;
   for(const P of hosts.values())if(P.some(x=>x<27&&!S.has(x)))clashes++;
   if(hosts.size!==55||clashes!==hosts.size)throw Error("uncovered direction not certified");
   results.push({r,candidates:hosts.size,mandatoryHostClashes:clashes})
  }
  out.push({b,d,results})
 }
 return out
}
console.log(JSON.stringify(verify(),null,2));
