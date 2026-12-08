'use strict';
function radialTripleExceptional(B,R,extend) {
 const {E,lift,den}=R,{C,I,O,add,sub,mul,sign}=E,sq=x=>mul(x,x),out=[],cache=[];
 function eqRad(a,b,d,c,e){const single=(a,b,d)=>{const s=sign(a),t=sign(b)*Number(sign(d)!==0);if(!s)return t;if(!t||t===s)return s;return s*sign(sub(sq(a),mul(sq(b),d)));};
  return single(a,b,d)===sign(c)*Number(sign(e)!==0)&&!single(sub(add(sq(a),mul(sq(b),d)),mul(sq(c),e)),mul(C(2),mul(a,b)),d);}
 function record(t,dir){const iv=t.iv;let h=cache.findIndex(s=>s.dir===dir&&B.A.overlap(s.iv,iv)&&eqRad(sub(mul(t.a,s.den),mul(s.a,t.den)),mul(t.b,s.den),t.d,mul(s.b,t.den),s.d));
  if(h<0){h=cache.length;cache.push({...t,dir});}return h;}
 function roots(p){const [c,b,a]=p;if(!sign(a)){return sign(b)?[{a:sub(O,c),b:O,d:O,den:b}]:[];}
  const d=sub(sq(b),mul(C(4),mul(a,c))),sd=sign(d);if(sd<0)return [];
  return (sd?[I,C(-1)]:[O]).map(s=>({a:sub(O,b),b:s,d,den:mul(C(2),a)}));
 }
 for(const q of R.cases){const nine=q.labels.slice(0,9),seen=new Set();
  for(let i=0;i<nine.length;i++)for(let j=0;j<i;j++)for(const rep of roots(nine[i].map((v,l)=>sub(v,nine[j][l])))){
   const F=extend(E,rep.d,B.A),n=[rep.a,rep.b],d=F.lift(rep.den);if(F.sign(n)*F.sign(d)<=0||!F.sign(F.sub(n,d)))continue;
   const z=[F.mul(d,d),F.mul(n,d),F.mul(n,n)],values=q.labels.map(p=>p.reduce((s,v,i)=>F.add(s,F.mul(F.lift(v),z[i])),F.O)),uniq=[];
   for(const h of values)if(!uniq.some(a=>!F.sign(F.sub(a,h))))uniq.push(h);
   if(uniq.length>8)continue;
   const t={...rep,iv:B.A.div(F.at(n),F.at(d))};seen.add(record(t,q.ids[0]));
  }
  out.push({ids:q.ids,ordinary:q.labels.length,finite:[...seen].sort((a,b)=>a-b)});
 }
 function seed(index){const t=cache[index],F=extend(E,t.d,B.A),n=[t.a,t.b];return {E:F,lift:a=>F.lift(lift(a)),den:F.mul(F.lift(den),F.lift(t.den)),W:R.rays[t.dir].map(v=>F.mul(F.lift(v),n))};}
 return {out,cache,seed};
}
module.exports={radialTripleExceptional};
