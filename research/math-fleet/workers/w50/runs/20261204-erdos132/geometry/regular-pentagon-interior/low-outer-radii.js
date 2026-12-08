'use strict';
function lowOuterProbes(bank,data,entry){
 const {I}=bank.E,{c,add,sub,mul,div,sqrt,overlap}=I,one=c(1),two=c(2),four=c(4),g=div(sub(sqrt(c(5)),one),two),T=[two,g,sub(I.neg(one),g)],H=entry.palette,h=8-H.length;
 const values=[],records=[],known=H.filter(z=>!data.old.includes(z)),forbid=(a,b)=>a<b?data.forbidden.has(a+','+b):data.forbidden.has(b+','+a);
 for(const L of known)for(let j=0;j<3;j++){
  const ell=div(data.hulls[L],four),D=sub(mul(T[j],T[j]),mul(four,sub(one,ell)));if(D[1]<0n)continue;
  for(const sign of [-1,1]){const r=div(add(T[j],mul(c(sign),sqrt(D))),two),sp=T.map(t=>mul(four,sub(add(one,mul(r,r)),mul(t,r))));sp[j]=data.hulls[L];
   if(new Set(bank.color([...H.map(x=>data.hulls[x]),...sp])).size>8)continue;
   values.push(...sp);records.push({r,actual:sp,anchor:j,L});
  }
 }
 const comps=bank.color(values),hulls=[];for(let i=0;i<values.length;i++){const j=comps[i],v=values[i],p=hulls[j];hulls[j]=p?[p[0]<v[0]?p[0]:v[0],p[1]>v[1]?p[1]:v[1]]:v.slice();}
 const options=[-1,...hulls.map((_,i)=>i)],slots=[],stats={probes:0,upper:0,failures:0},failures=[],maxBase=Math.max(...entry.sets.map(s=>s.length));
 function evaluate(){const live=new Map(),valid=[...known.map(v=>data.hulls[v]),...slots.map(z=>z<0?null:hulls[z])];
  for(let p=0;p<records.length;p++){const z=records[p],choices=z.actual.map((d,j)=>valid.flatMap((iv,i)=>((j!==z.anchor||i<known.length&&known[i]===z.L)&&iv&&overlap(iv,d))?[i]:[]));
   for(const a of choices[0])for(const b of choices[1])for(const c0 of choices[2]){const tt=[a,b,c0];if(new Set(tt).size!==3)continue;const kk=tt.filter(i=>i<known.length).map(i=>known[i]);if(kk.some((v,j)=>kk.slice(0,j).some(w=>forbid(v,w))))continue;
    const mask=tt.reduce((x,i)=>x|(1<<i),0);if(!live.has(mask))live.set(mask,new Set());live.get(mask).add(p);}
  }
  if(h===3){const m=7<<known.length;if(!live.has(m))live.set(m,new Set([-1]));}
  const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;},masks=[...live.keys()];let best=0;function go(k,rest){best=Math.max(best,k);for(let i=0;i<rest.length;i++)go(k+1,rest.slice(i+1).filter(w=>pop(w&rest[i])<2));}go(0,masks);
  const upper=2*best+maxBase;stats.probes++;stats.upper=Math.max(stats.upper,upper);if(upper>=17){stats.failures++;failures.push({slots:slots.slice(),masks:masks.map(m=>[m,[...live.get(m)]])});}
 }
 function fill(start){if(slots.length===h){evaluate();return;}for(let i=start;i<options.length;i++){slots.push(options[i]);fill(i);slots.pop();}}fill(0);
 return {stats,failures,records,hulls,known};
}
module.exports={lowOuterProbes};
