'use strict';
function exhaustedWords(K,P,chart) {
 const {O,I,C,k,add,sub,mul}=K,{trim,plus,minus,scale,times,normalize,gcd,quot,derivative}=P,{Q,L}=chart;
 if(L.length!==8)throw Error('need an exhausted palette');const fs=[];
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let l=j+1;l<5;l++){const p=K.pins[i],e=K.pins[j].map((v,b)=>sub(v,p[b])),f=K.pins[l].map((v,b)=>sub(v,p[b])),h=mul(C(2),mul(k,sub(mul(e[0],f[1]),mul(e[1],f[0]))));fs.push({i,j,l,e,f,h});}
 const common=fs.reduce((v,q)=>mul(v,q.h),I),c=fs.slice(1).reduce((v,q)=>mul(v,q.h),I),{e,f}=fs[0],den=scale(Q[0],common),pins=K.pins.map(p=>p.map(x=>scale(den,x))),pal=L.map(v=>scale(times(Q[0],v),mul(common,common)));
 function norm(x,y){return plus(times(x,x),scale(times(y,y),k));}
 const pool=[],stats={words:512,free:0,finite:0},key=a=>a.map(v=>v.join(',')).join('/');
 function restrict(a,choices){if(choices.some(p=>!p.length))return a;const out=new Map();for(const v of a)for(const p of choices){const g=v.length?gcd(v,p):normalize(p);if(g.length>1)out.set(key(g),g);}return [...out.values()];}
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let l=0;l<8;l++){const a=minus(L[i],L[j]),b=minus(L[i],L[l]),x=scale(minus(scale(a,f[1]),scale(b,e[1])),mul(k,c)),y=scale(minus(scale(b,e[0]),scale(a,f[0])),c);
  const dst=h=>norm(minus(x,pins[h][0]),minus(y,pins[h][1])),z=normalize(minus(dst(0),pal[i]));if(z.length===1)continue;
  let supports=[z];for(const n of [3,4]){const d=dst(n);supports=restrict(supports,pal.map(h=>minus(d,h)));if(!supports.length)break;}
  for(let f of supports){if(f.length){f=quot(f,gcd(f,derivative(f)));for(const b of chart.ban){if(f.length<2)break;const g=gcd(f,b);if(g.length>1)f=quot(f,g);}if(f.length<2)continue;stats.finite++;}
   else stats.free++;pool.push({x,y,f,w:64*i+8*j+l});}
 }
 return {pins,den,palette:pal,pool,stats};
}
function exhaustedSupports(data,buildBank,cap) {
 const {K,P,r,chart}=data,B=buildBank(data,K,P,q=>!q.f.length),ids=new Map(),id=p=>{const t=p.map(v=>v.join(',')).join('/');if(!ids.has(t))ids.set(t,ids.size);return ids.get(t);};
 const known=new Set(B.known.map(id)),edge=B.edge.map(row=>row.map(id)),generic=cap(edge,known);if(generic>=17)throw Error('generic exhausted host');
 const supports=new Map(),key=f=>f.map(a=>a.join(',')).join('/');
 function insert(f,clean){if(f.length<2)return;f=P.normalize(f);if(clean){f=P.quot(f,P.gcd(f,P.derivative(f)));for(const b of chart.ban){if(f.length<2)break;const g=P.gcd(f,b);if(g.length>1)f=P.quot(f,g);}}if(f.length>1)supports.set(key(f),f);}
 r.pool.forEach(q=>insert(q.f,false));let tests=0;if(B.all.length>=17)for(const row of B.edge)for(const d of row)if(!known.has(id(d)))for(const h of B.known){tests++;insert(P.minus(d,h),true);}
 return {generic,positions:B.all.length,tests,supports:[...supports.values()],anchors:B.all.slice(0,6)};
}
module.exports={exhaustedWords,exhaustedSupports};
