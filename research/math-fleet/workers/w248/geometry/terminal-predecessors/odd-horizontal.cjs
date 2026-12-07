/** Rebuild both true metrics, equal-height edges, faces, and exact component charges. */
function level(n) {
  const mod=x=>(x%n+n)%n;
  const pack=([a,b,c,d])=>((mod(a)*n+mod(b))*n+mod(c))*n+mod(d);
  const unpack=k=>[Math.floor(k/n**3),Math.floor(k/n**2)%n,Math.floor(k/n)%n,k%n];
  const neg=v=>pack(unpack(v).map(x=>-x));
  const can=v=>Math.min(v,neg(v));
  const rotate=v=>{const [a,b,c,d]=unpack(v);return pack([b,-a,d,-c])};
  const shear=(v,e)=>{const [a,b,c,d]=unpack(v);return pack([a,b+e*a,c,d+e*c])};
  const sq=v=>can(rotate(v));
  const tq=(v,e)=>can(shear(v,e));
  const id=pack([1,0,0,1]);
  function census(start, adj) {
    const h=new Map([[start,0]]),q=[start],graph=new Map(), layers=[];
    for(let i=0;i<q.length;i++) {
      const v=q[i],d=h.get(v),ns=adj(v);graph.set(v,ns);
      (layers[d]??=[]).push(v);
      for(const w of ns) if(!h.has(w)){h.set(w,d+1);q.push(w)}
    }
    const horizontal=layers.map((a,d)=>a.reduce((s,v)=>s+graph.get(v).filter(w=>w>v&&h.get(w)===d).length,0));
    return {h,graph,layers,horizontal};
  }
  const G=census(id,v=>[rotate(v),neg(rotate(v)),shear(v,1),shear(v,-1)]);
  const Q=census(can(id),v=>[sq(v),tq(v,1),tq(v,-1)]);
  function check(ok,label){if(!ok)throw Error('n='+n+' '+label)}
  check(G.h.size===2*Q.h.size,'order');
  const faces=[],at=new Map(),done=new Set();
  for(const v of Q.h.keys()){
    let w=v,seq=[];
    for(let i=0;i<3;i++){seq.push(w,sq(w));w=tq(sq(w),1)}
    check(w===v&&new Set(seq).size===6,'native hexagon');
    const key=seq.slice().sort((a,b)=>a-b).join(',');
    if(done.has(key))continue;
    done.add(key);const idx=faces.push(seq)-1;
    for(const z of seq){if(!at.has(z))at.set(z,[]);at.get(z).push(idx)}
  }
  for(const fs of at.values())check(fs.length===2,'two faces');
  const dual=faces.map(()=>new Set());
  for(const [a,b] of at.values()){dual[a].add(b);dual[b].add(a)}
  const out={n,order:G.h.size,components:0,horizontal_empty_charge_pairs:0,two_rank_tests:0,
    horizontal_signed:G.horizontal.reduce((a,b)=>a+b,0),horizontal_projective:Q.horizontal.reduce((a,b)=>a+b,0),
    tested_component_vertices:0};
  for(let j=1;j<Q.layers.length;j++){
    const B=Q.horizontal.slice(j+1,j+3).reduce((a,b)=>a+b,0);
    const Bs=G.horizontal.slice(j+1,j+3).reduce((a,b)=>a+b,0);
    check(B<=Bs+12,'signed split edge transfer');
    const remain=new Set(Q.layers.slice(j).flat());
    while(remain.size){
      const x=remain.values().next().value;remain.delete(x);
      const q=[x],C=new Set(q);
      for(let i=0;i<q.length;i++)for(const w of Q.graph.get(q[i]))if(remain.delete(w)){q.push(w);C.add(w)}
      const F=new Set();
      for(const v of q)for(const f of at.get(v))if(faces[f].every(w=>C.has(w)))F.add(f);
      let k=0;const todo=new Set(F);
      while(todo.size){
        const f=todo.values().next().value;todo.delete(f);const walk=[f];k++;
        for(let i=0;i<walk.length;i++)for(const z of dual[walk[i]])if(todo.delete(z))walk.push(z);
      }
      const d=q.map(v=>Q.graph.get(v).filter(w=>C.has(w)).length);
      const tau=d.reduce((a,b)=>a+b,0)/2-q.length+1-F.size;
      const psets=new Set(),charged=new Set();
      let b0=0,h=0,m=0,t=0,deep=0;
      for(let i=0;i<q.length;i++){
        const v=q[i],r=Q.h.get(v);
        if(r===j){h++;if(!d[i])b0++;if(d[i]===2)charged.add(v)}
        if(r===j+1)m++;
        if(r===j+2)t++;
        if(r>=j+3)deep++;
        if(r>=j+2)charged.add(v);
        if(at.get(v).some(f=>F.has(f)))psets.add(Math.min(v,sq(v)));
      }
      let A=0,BD=0,empty=0,E=0,A0=0;
      for(const v of psets){
        const w=sq(v),num=Number(charged.has(v))+Number(charged.has(w));
        const shared=at.get(v).every(f=>F.has(f));
        if(shared)A++;else BD++;
        if(num===0)empty++;if(num===2)E++;
        if(shared&&num===1)A0++;
      }
      E+=[...charged].filter(v=>!psets.has(Math.min(v,sq(v)))).length;
      const beta=A-F.size+k;
      check(beta>=0&&beta<=tau,'homology ranks');
      check(m-h===2*tau+beta-k-2+b0-E+empty,'Euler with horizontal charge');
      check(t<=BD+2*E,'high normal shared coverage');
      check(deep<=2*E&&empty<=B,'deep/horizontal control');
      let contact=0,horiz=0,pairs=0;
      for(const v of q){
        const y=sq(v);
        if(Q.h.get(v)===j+2&&Q.h.get(y)===j+1&&[tq(y,1),tq(y,-1)].some(z=>Q.h.get(z)===j+2))contact++;
      }
      for(const f of F){
        let shared=0;
        for(let i=0;i<6;i+=2){
          const v=faces[f][i],w=sq(v);
          if(at.get(v).every(z=>F.has(z))&&Number(charged.has(v))+Number(charged.has(w))===1)shared++;
        }
        pairs+=shared*(shared-1)/2;
      }
      check(contact+B>=pairs&&pairs>=2*A0-F.size,'mixed count with equal-height translations');
      out.components++;out.tested_component_vertices+=q.length;out.horizontal_empty_charge_pairs+=empty;
    }
    out.two_rank_tests++;
  }
  return out;
}
const data=[];for(let n=5;n<=29;n+=2)data.push(level(n));
console.log(JSON.stringify(data));
